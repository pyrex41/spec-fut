<?php
// PHP reference for the codec differential (G2-30a; checks/check-codec.sh).
// Reads checks/codec/php-corpus.tsv (OP <TAB> INPUT) on stdin and writes
// OP <TAB> INPUT <TAB> OUTPUT on stdout; that output is checks/codec/php-fixtures.tsv.
// Run with the pinned PHP 8.2 (nixos-25.11 php82; prod runs PHP 8.2.29).
// No strict_types: request values reach these functions under PHP's default coercion.
//
// What is PHP's own behaviour here (the differential's subject): DateTime formatting
// (Carbon's toIso8601ZuluString 'Y-m-d\TH:i:s\Z', toIso8601String DATE_ATOM,
// toISOString 'Y-m-d\TH:i:s.u\Z', 'Y-m-d H:i:s', 'Y-m-d H:i:s.u' [I: Carbon]),
// json_encode / json_decode, base64_decode strict, trim, floor, empty(), ==,
// is_numeric, mb_strlen, (float) of a decimal string. decodeCursor/encodeCursor are
// transcribed from the PHP backend @a0d8fa2d app/Rest/V3/Classes/Pagination/CursorPaginator.php
// (:334-431, :440-478, :488-508). The domain guards marked "domain" are the codec's
// declared input domain (G2-30a RECORD), not PHP behaviour.
error_reporting(E_ALL);
set_error_handler(function ($no, $str) { throw new ErrorException($str, 0, $no); });
date_default_timezone_set('UTC');

function tag($v) {
    $j = json_encode($v);
    return gettype($v) . '|' . ($j === false ? 'ENC_FAIL' : $j);
}
function instant(int $us): DateTimeImmutable {
    $sec = intdiv($us, 1000000);
    $frac = $us % 1000000;
    if ($frac < 0) { $frac += 1000000; $sec -= 1; }
    $d = (new DateTimeImmutable('@' . $sec))->setTimezone(new DateTimeZone('UTC'));
    return $d->setTime((int)$d->format('H'), (int)$d->format('i'), (int)$d->format('s'), $frac);
}
function day(int $days): DateTimeImmutable {
    return (new DateTimeImmutable('@' . ($days * 86400)))->setTimezone(new DateTimeZone('UTC'));
}
function ser(string $fmt, string $kind, string $in): string {
    switch ($fmt) {
        case 'F1_ymd': return json_encode(day((int)$in)->format('Y-m-d'));
        case 'F3_date_as_zulu_midnight': return json_encode(day((int)$in)->format('Y-m-d\T00:00:00\Z'));
        case 'F2_iso_zulu': return json_encode(instant((int)$in)->format('Y-m-d\TH:i:s\Z'));
        case 'F4_iso_offset': return json_encode(instant((int)$in)->format(DATE_ATOM));
        case 'F5_ymd_hms': return json_encode(instant((int)$in)->format('Y-m-d H:i:s'));
        case 'F6_iso_micro_zulu': return json_encode(instant((int)$in)->format('Y-m-d\TH:i:s.u\Z'));
        case 'F8_cursor': return json_encode(instant((int)$in)->format('Y-m-d H:i:s.u'));
        case 'json_bool': return json_encode((bool)(int)$in);
        case 'yes_no': return json_encode((int)$in ? 'Yes' : 'No');
        case 'zero_one': return json_encode((int)$in);
        case 'decimal_number': return json_encode((float)$in);
        case 'decimal_string': return json_encode($in);
        case 'enum_spelling': return json_encode(json_decode($in));
    }
    throw new Exception("no format $fmt");
}
function rule(string $r, $v) {
    if (preg_match('/^(\w+)\((.*)\)$/', $r, $m)) { $name = $m[1]; $args = json_decode('[' . $m[2] . ']'); }
    else { $name = $r; $args = []; }
    switch ($name) {
        case 'empty_to_null':
            $f = function ($v) use (&$f) { return is_array($v) ? array_map($f, $v) : ($v === '' ? null : $v); };
            return $v === 'ABSENT' ? $v : $f($v);
        case 'trim':
            if ($v === null || $v === 'ABSENT') return $v;
            if (!is_string($v)) throw new DomainException('bad_input');            // domain
            return trim($v);
        case 'floor':
            if ($v === null || $v === 'ABSENT') return $v;
            if (!is_int($v) && !is_float($v) && !is_string($v)) throw new DomainException('not_numeric'); // domain
            try { $f = floor($v); } catch (TypeError $e) { throw new DomainException('not_numeric'); }
            if (is_nan($f) || is_infinite($f) || $f < -9.2233720368547758E18 || $f >= 9.2233720368547758E18)
                throw new DomainException('out_of_range');                         // domain
            return (int)$f;
        case 'clamp':
            if ($v === null || $v === 'ABSENT') return $v;
            if (is_string($v) && preg_match('/^-?[0-9]+$/', $v)) $v = (int)$v;      // domain [I]
            if (!is_int($v)) throw new DomainException('not_int');
            return max($args[0], min($args[1], $v));
        case 'max_len':
            if ($v !== 'ABSENT' && is_string($v) && mb_strlen($v) > $args[0]) throw new DomainException('too_long');
            return $v;
        case 'default':
            return ($v === null || $v === 'ABSENT') ? $args[0] : $v;
        case 'php_empty_to_null':
            return $v === 'ABSENT' ? $v : (empty($v) ? null : $v);
        case 'php_loose_eq':
            return $v === 'ABSENT' ? false : $v == $args[0];
    }
    throw new DomainException('unknown_rule');
}
// --- the PHP backend @a0d8fa2d CursorPaginator.php, transcribed ---
const ALIASES = ['created' => 'created_at'];
function rowAttribute(string $column): string { $pos = strrpos($column, '.'); return $pos === false ? $column : substr($column, $pos + 1); }
function payloadKey(string $column): string { $a = rowAttribute($column); return ALIASES[$a] ?? $a; }
function decodeCursor(string $cursor, array $expectedColumns, string $expectedResource, ?string $expectedScope = null): array {
    $base64  = strtr($cursor, '-_', '+/');
    $padding = strlen($base64) % 4;
    if ($padding !== 0) { $base64 .= str_repeat('=', 4 - $padding); }
    $json = base64_decode($base64, true);
    if ($json === false) { throw new RuntimeException('Cursor is not valid base64url.'); }
    $data = json_decode($json, true);
    if (!is_array($data)) { throw new RuntimeException('Cursor payload is not a valid JSON object.'); }
    $resource = $data['r'] ?? null;
    if (!is_string($resource) || $resource === '') { throw new RuntimeException('Cursor does not identify the resource it was issued for.'); }
    if ($resource !== $expectedResource) { throw new RuntimeException("Cursor was issued for \"{$resource}\" and cannot be used to page \"{$expectedResource}\"."); }
    if ($expectedScope !== null) {
        $scope = $data['s'] ?? null;
        if (!is_string($scope) || $scope === '') { throw new RuntimeException("Cursor does not identify the listing it was issued by, so it cannot be used to page \"{$expectedScope}\"."); }
        if ($scope !== $expectedScope) { throw new RuntimeException("Cursor was issued by \"{$scope}\" and cannot be used to page \"{$expectedScope}\"."); }
    }
    foreach ($expectedColumns as $col) {
        $key = payloadKey($col);
        if (!array_key_exists($key, $data)) { throw new RuntimeException("Cursor is missing required field \"{$key}\"."); }
    }
    $lastKey = payloadKey((string) end($expectedColumns));
    if ($data[$lastKey] === null) { throw new RuntimeException("Cursor field \"{$lastKey}\" must not be null."); }
    $direction = $data['d'] ?? 'n';
    if ($direction !== 'n' && $direction !== 'p') { throw new RuntimeException('Cursor carries an unknown direction.'); }
    $data['d'] = $direction;
    return $data;
}
function encodeCursor(array $columns, $row, string $resource, string $direction = 'n', ?string $scope = null): string {
    $payload = ['r' => $resource, 'd' => $direction];
    if ($scope !== null) { $payload['s'] = $scope; }
    foreach ($columns as $col) {
        $key = payloadKey($col); $attribute = rowAttribute($col);
        $value = $row[$attribute] ?? null;
        if ($value instanceof \DateTimeInterface) { $value = $value->format('Y-m-d H:i:s.u'); }
        $payload[$key] = $value;
    }
    $json = json_encode($payload, JSON_UNESCAPED_UNICODE);
    $base64 = base64_encode($json);
    return rtrim(strtr($base64, '+/', '-_'), '=');
}
// --- end transcription ---

function run(string $op, string $in): string {
    $p = explode(':', $op);
    try {
        switch ($p[0]) {
            case 'ser': return ser($p[1], $p[2], $in);
            case 'text': return json_encode(json_decode($in));
            case 'rule':
                $v = $in === 'ABSENT' ? 'ABSENT' : json_decode($in, true);
                foreach (array_slice($p, 1) as $r) { $v = rule($r, $v); }
                return $v === 'ABSENT' ? 'absent' : tag($v);
            case 'numeric':
                $s = json_decode($in);
                return is_numeric($s) ? tag($s + 0) : 'NOT';
            case 'json':
                $v = json_decode(hex2bin($in), true);
                return json_last_error() !== JSON_ERROR_NONE ? 'ERR' : tag($v);
            case 'cdec':
                $scope = $p[2] === '-' ? null : $p[2];
                $d = decodeCursor(json_decode($in), explode(',', $p[3]), $p[1], $scope);
                return 'OK|' . tag($d);
            case 'cenc':
                $scope = $p[3] === '-' ? null : $p[3];
                $cols = []; $row = [];
                foreach (json_decode($in, true) as [$c, $v]) {
                    $cols[] = $c;
                    $row[rowAttribute($c)] = is_array($v) ? instant($v['dt']) : $v;
                }
                return encodeCursor($cols, $row, $p[1], $p[2], $scope);
        }
        return 'BAD_OP';
    } catch (DomainException $e) {
        return 'ERR:' . $e->getMessage();
    } catch (RuntimeException $e) {
        return 'ERR|' . $e->getMessage();
    }
}
while (($line = fgets(STDIN)) !== false) {
    $line = rtrim($line, "\n");
    if ($line === '' || $line[0] === '#') continue;
    [$op, $in] = explode("\t", $line, 2);
    echo $op, "\t", $in, "\t", run($op, $in), "\n";
}

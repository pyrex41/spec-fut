(query qx (db tenant) (params (p uid)) (body (where (from issue i) (is-null i.code))) (result (record)) (cardinality many))

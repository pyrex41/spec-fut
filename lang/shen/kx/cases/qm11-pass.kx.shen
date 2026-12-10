(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= i.code i.name))) (result (record)) (cardinality many))

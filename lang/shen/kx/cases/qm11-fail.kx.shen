(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= i.code i.label))) (result (record)) (cardinality many))

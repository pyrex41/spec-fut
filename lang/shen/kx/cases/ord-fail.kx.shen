(query qx (db tenant) (params (p uid)) (body (order (where (from issue i) (= i.project_id p)))) (result (record)) (cardinality many))

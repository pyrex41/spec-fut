(query qx (db tenant) (params (p uid)) (body (order (where (from issue i) (= i.project_id p)) i.kind (nulls-high i.pseq) i.id)) (result (record)) (cardinality many))

(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys) (aggs (m (max i.kind))))) (result (record)) (cardinality one))

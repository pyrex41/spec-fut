(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys) (aggs (m (max i.state))))) (result (record)) (cardinality one))

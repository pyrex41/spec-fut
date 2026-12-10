(query qx (db tenant) (params (p uid))
  (body (where (left-join (from issue i) (from tag t) (= t.issue_id i.id)) (is-null t.id))) (result (record)) (cardinality many))

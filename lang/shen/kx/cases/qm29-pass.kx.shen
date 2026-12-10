(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= (div i.seq_num 2) 1))) (result (record)) (cardinality many))

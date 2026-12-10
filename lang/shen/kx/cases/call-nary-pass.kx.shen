(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (let a (inc1 1)) (let b (pick2 a 2)) (let d (pick3 a b 3)) (let e (pick4 a b d 4)) (let n (nm c e)) (respond 201 e)))

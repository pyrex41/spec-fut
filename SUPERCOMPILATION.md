# Supercompilation qualification

Baseline 436f744. The previous Darwin run failed query, PostgreSQL and compiler checks.
Plan: restore Q-IR, implement typed driving with independent validation, exercise recursive fusion and interpreter specialization, integrate runtime and benchmark both paths. Keep empirical measurements separate from proofs.

## Q-IR baseline repair
Normalized pairs now pass the same name/type checks on reentry. Column lookup returns its two values outside the single-value search. Local q-core and q-compiler tests passed (23).

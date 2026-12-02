# Squarefree shifts by powers of two

AI-assisted drafts. Both the one- and two-power questions remain open. We make no priority claim and have not obtained peer review.

DensitySquarefree.tex proves existence and local approximation of the exceptional densities, and gives computer-assisted upper bounds. ConditionalSquarefree.tex gives a power-saving estimate under a hypothesis on Wieferich primes. SparseShifts.lean checks the finite CRT count and a coset pigeonhole lemma given its numerical hypotheses. Neither the asymptotics nor the numerical data are verified in Lean. The environment is Lean 4.33.1 with Mathlib as pinned by formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

## Reproduce the numerical part

1. Save the [minus](https://raw.githubusercontent.com/postvakje/Reformatted-Cunningham-Project-tables/dff2e282ff15399b16b4fb840a410aa2a37076b7/pmain422_table2-.json) and [plus](https://raw.githubusercontent.com/postvakje/Reformatted-Cunningham-Project-tables/dff2e282ff15399b16b4fb840a410aa2a37076b7/pmain422_table2%2B.json) tables as c-.json and c+.json. These are Cunningham Project data reformatted by Chai Wah Wu. The input byte hashes are checked.
2. Run `python Orders.py` and `gp -q -f -s 128M checks.gp`. Require the output `VERIFIED 4275` and no errors (tested in PARI/GP 2.17.3). The separate published search for Wieferich primes below 6×10¹⁵ is cited in the paper and was not rerun.
3. Run `python Moment.py`, then `python Cosets.py` (optional gmpy2 for speed). Require `VERIFIED 1 41`. The latter checks 3,429,087 gcd bounds for orders 1207 through 49,486. Python 3.12 was used. The checks do not need network access once these two data files have been saved.

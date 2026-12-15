# Kronecker coefficients for partitions of bounded Durfee rank

Nicholas Coleman and Dima Pasechnik

## Building the paper

Keep `Hook_constituents.tex` and `Hook_constituents.bib` in the same directory.
The paper uses pdfLaTeX, the AMS packages, newpx and TikZ. The bibliography
uses biblatex with Biber. The three figures are drawn directly in LaTeX.

From this directory, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error Hook_constituents.tex
```

For a manual build, run

```sh
pdflatex Hook_constituents.tex
biber Hook_constituents
pdflatex Hook_constituents.tex
pdflatex Hook_constituents.tex
```

Edit the references in the UTF-8 `.bib` file. The bibliography is sorted by
author, year and title. The titles link to the published works when a DOI is
available. The arXiv links identify the preprints used for the cited numbering.

The computational checks are optional. The proofs in the paper do not require
their output.

## Computing coefficients

Start Python 3.10 or later in the `checks` directory. The carry algorithms
use only the standard library.
The two tuples in a Frobenius pair give the arm lengths and leg lengths,
respectively, in strictly decreasing order, excluding the diagonal boxes.

```python
from carry_kronecker import frobenius, kronecker, hooks
from tree_check import tree_kronecker

lam = frobenius((2, 1))
assert lam == ((1,), (1,))
assert kronecker(lam, lam, lam) == 1
assert hooks(lam, lam) == [1, 1, 1]
assert tree_kronecker(lam, lam, lam) == 1

# Supply binary coordinates directly for very large n.
r = 2**1000 + 3
rho = ((2*r-1, r-2), (1, 0))
assert kronecker(rho, rho, rho) == 2**999 + 2
```

The function `hooks(lam, mu)` lists the coefficients in order of increasing
leg length from 0 through n−1. Its output requires n entries. For a
single leg a, call `kronecker(lam, mu, ((n-1-a,), (a,)))` instead.
All input partitions must be nonempty and have the same size.

The proof counts operations using dense tables. The implementation
uses sparse dictionaries and packs each carry vector into disjoint
bit fields of one Python integer. It skips zero counts and any partial
sum that exceeds the remaining right-hand side. For simultaneous
hooks the maximum remaining leg for a given low-bit prefix is used.
These changes save space for small examples. State counts can still
grow quickly with rank, even for moderate input sizes.

Theorem 1.1(i) gives two ways to compute one coefficient. The function
`kronecker` updates a vector of counts using additions and subtractions.
The function `tree_kronecker` constructs sparse transition matrices on
reachable carries and multiplies successive blocks in a balanced tree.
Both return exact Python integers. The tests check the algebra and the
answers. They do not measure the cost of the fast integer multiplication
algorithm used in the asymptotic bound.

## Reproducing the checks

Run these commands from the directory containing the LaTeX source.

The reference run used Python 3.14.10, SymPy 1.14.0, lrcalc 2.1 and GAP 4.16.1.
The flow and Littlewood–Richardson checks use the Python interface to lrcalc.
Run Python with assertions enabled. The GAP script uses the built-in
symmetric group character tables.

```sh
python3 -m doctest checks/carry_kronecker.py
python3 checks/carry_kronecker.py
python3 checks/check_carries.py
python3 checks/tree_check.py
python3 checks/matrices_and_arrays.py
python3 checks/hook_dp.py
python3 checks/flows_and_examples.py
python3 checks/lr_examples.py
gap -q -b checks/hook_tables.g
```

The file `checks/expected.txt` contains the combined standard output in this
order, with carriage returns removed.

- `carry_kronecker.py` implements both the digit recurrence in Section 4.1
  and shared computation for all hook legs in Section 4.3.
- `check_carries.py` compares the results with independent character inner
  products for all unordered triples and all hook legs for unordered pairs
  through size 7. The totals are 1,100 triples and 1,461 hook values.
  It also checks an answer with 1,000 bits. Use `--through 5` to shorten
  the exhaustive part.
- `tree_check.py` implements the balanced product of Section 4.2.
  It checks 134 unordered triples through size 5, four more triples of
  sizes 9, 12, 17 and 23, and the two-row family with r = 2^128 + 3.
- `matrices_and_arrays.py` implements the signed formulas in Theorem 1.2
  and Proposition 3.1. It compares them with character scalar products
  computed independently by Murnaghan–Nakayama. It tests all unordered pairs
  with every hook leg for sizes 1 through 9, and all unordered triples for
  sizes 1 through 6, allowing repeated partitions.
- `hook_dp.py` implements the row recurrence of Proposition 6.1.
  Its function `hook_polynomial(lam, mu)` accepts two nonempty partitions
  of the same size as decreasing tuples of parts, allowing equal parts.
  It returns the multiplicities in order of increasing leg length.
  The check compares all 7,670 values for 957 unordered pairs through
  size 9 with independent character scalar products.
- `flows_and_examples.py` checks the eighteen entries of the two matrices in
  Section 9 by exact symbolic arithmetic with SymPy. It verifies the
  coefficient formulas as identities of rational functions using the Euler
  derivative. A separate calculation using skew Schur coefficients verifies
  the hook values for the self-conjugate family for 0 ≤ m ≤ 10 and
  0 ≤ j ≤ 2m+1. The last two lines for m = 10 reproduce the numerical
  table in Section 10.
- `lr_examples.py` tests preservation of the Littlewood–Richardson coefficient
  for all input sizes 1 through 7, using the smaller value T = 2m+1, which
  already suffices for the coefficient identity. It also tests the cubic
  family through s = 10, comparing both dimensions with direct hook products.
- `hook_tables.g` checks the upper bound, the characterization of all pairs
  attaining equality and the exact size threshold against GAP character
  tables through n = 18. It uses unordered pairs and the shorter leg by
  symmetry. There are 633,690 comparisons.

These are finite tests except for the symbolic rational-function identities.
In particular there is no implementation of Barvinok's algorithm in the archive.

### Why the two-row test has the stated answer

For n = 3r, put ρ = (2r,r). Let X_j be the permutation character on
j-subsets. Pieri's rule gives χ^ρ = X_r − X_{r−1}. The dimension of
the invariants on triples of subsets is the number of orbits, one
per table of the eight membership patterns. For subset sizes at most r
the union always has size at most n, so the number outside the union
is determined and imposes no further restriction.

Taking the difference between sizes r and r−1 on each axis cancels
the three singleton factors in the generating function. The remaining
coefficient is that of x^r y^r z^r in

    1 / ((1−xy)(1−xz)(1−yz)(1−xyz)).

The three pairwise exponents must all equal the same integer j,
and the triple exponent is r−2j. Thus g(ρ,ρ,ρ) = floor(r/2)+1.
With r = 2^1000+3 this equals 2^999+2.

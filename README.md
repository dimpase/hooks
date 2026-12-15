# Hook constituents in Lean 4

This is a partial formalisation of the Coleman–Pasechnik manuscript *Kronecker coefficients for partitions of bounded Durfee rank* and the separate argument about computing the classical character formula. The two most useful entry points are [Main.lean](HookMathlib/HookMathlib/Main.lean) for the general interpolation theorem and [S3.lean](HookMathlib/HookMathlib/S3.lean) for a complete calculation with actual representations.

**Scope.** The conjugacy class formula and finite difference extraction are proved for symmetric groups of arbitrary degree. The binary carry calculation is proved for the signed system of equations. The identification of that system with the Specht tensor multiplicity for arbitrary partitions is open in this project. Consequently this archive does not certify the full main theorem of the paper.

## Installation and verification

The two sibling projects use Lean **4.36.0**. Keep their directories together. The Lean version is fixed by each `lean-toolchain` file, and the exact revisions of Mathlib and its dependencies are recorded in `HookMathlib/lake-manifest.json`. Mathlib is pinned to `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

On Linux, check for `elan` with `elan --version`. If it is missing, install [Elan](https://github.com/leanprover/elan) for your user account. With Bash, Git, curl and unzip available, the following commands download the installer for inspection and then run it without setting a global default toolchain.

```bash
curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
less elan-init.sh
sh elan-init.sh -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
```

If Elan is already installed, start here in the directory containing the downloaded archive.

```bash
unzip Hook_constituents_Lean.zip
cd Hook_constituents_Lean
elan toolchain install leanprover/lean4:v4.36.0
bash verify.sh
```

The toolchain step can be skipped when `elan toolchain list` already includes that release. Lake comes with Lean. The first full build needs network access to fetch the pinned Git dependencies and the compiled Mathlib modules. Allow several GB of free space. Keep the manifest to reproduce these versions.

- `bash verify.sh --core` checks the executable algorithms, proofs and examples in `HookLean` using only Lean and its standard library. With the toolchain installed it can run offline.
- `bash verify.sh` also checks `HookMathlib`, including the connection with representations. It asks for the cache of the Mathlib imports used here.
- `bash verify.sh --offline` skips the cache request on subsequent builds with all dependencies present.

To inspect proofs interactively, open the relevant package directory in an editor with Lean 4 support. To check a single file after the build, run the following from the extracted directory.

```bash
cd HookMathlib
lake env lean HookMathlib/S3.lean
```

## A small computation

From the extracted directory, run

```bash
cd HookLean
lake env lean Demo.lean
lake env lean --run Compute.lean 2,2 3,1 3,1
```

The last command prints `1` for \(g((2,2),(3,1),(3,1))\). Supply three partitions of the same positive integer as comma-separated, weakly decreasing lists of positive parts. The example calculator evaluates a Jacobi–Trudi determinant by Laplace expansion. Use small inputs. The carry functions are also executable mathematical specifications, with functional tables that may recompute entries.

The first demo prints \(2,0,-1\) for the standard character of \(S_3\) on \(1^3,2\,1,3\). The list \([1,1,1]\) gives the multiplicities in its tensor square in increasing order of hook leg. The last pair \((30,135)\) counts sample calls and subtractions for one interpolation at \(n=6\).

An **optional numerical test** in the same directory takes a few minutes with Python 3.9 or newer. It needs no third-party Python packages.

```bash
python3 check_rows.py
```

It compares every entry of the character tables computed by Lean for \(1\le n\le 10\) with an independent Murnaghan–Nakayama recursion on beta numbers, checking that each pair of partitions occurs exactly once. All 3,582 values agreed in the test run. This supplies evidence beyond the sizes handled by the formal example.

## What Lean proves

The main namespace is `HookLean`. Representation results live in `HookLean.Symmetric`, and the hook polynomial in `HookLean.Hooks`. Files below are named relative to the corresponding package's module directory.

### 1. The classical formula and its bit sizes

For finite-dimensional representations \(\rho,\sigma,\tau\) of \(S_n\) over a field of characteristic zero, the target is defined in [Multiplicity.lean](HookMathlib/HookMathlib/Multiplicity.lean) by

\[
 m(\rho,\sigma,\tau)=\dim_K\operatorname{Hom}_{S_n}(\tau,\rho\otimes\sigma).
\]

This gives the Kronecker coefficient when the three representations are the corresponding Specht modules. The representation-theoretic definition is independent of the algorithm.

- `Power`, `Integral` and `CharacterRow` prove integrality of character values, including `symmetric_integer`. The proof uses conjugacy of generators, averaging over cyclic subgroups and the integrality of a rational algebraic integer.
- `Index`, `Partition` and `ClassSize` account for fixed points, identify the layers with Mathlib partitions and prove the class sizes. In `HookLean.Symmetric.class_formula` the integer class sum divided by \(n!\) equals \(m\).
- `Orthogonality` and `CharacterRow` give \(|\chi(a)|^2\le z_a\). For irreducibles over an algebraically closed field of characteristic zero and \(n>0\), `class_sum_bits` gives at most \(4n\,b(n)\) magnitude bits in **every prefix** of the numerator, where \(b(n)=\lfloor\log_2 n\rfloor+1\).

### 2. Obtaining all entries of a row from samples

For cycle multiplicities \(a=(a_1,\ldots,a_n)\) let \(|a|_w=\sum_i i a_i\), \(D_n=\{a:|a|_w\le n\}\), and \(a!=\prod_i a_i!\). The evaluator is specified by the integer polynomial

\[
 F_\rho(x)=\sum_{g\in S_n}\chi^\rho(g)\prod_i (i x_i)^{a_i(g)}
          =\sum_{|a|_w=n}\frac{n!}{a!}\chi^\rho(a)x^a .
\]

[Extraction.lean](HookLean/HookLean/Extraction.lean) proves the weighted monomial identity. A monomial surviving the mixed difference must dominate the difference index coordinatewise. At equal weight this forces equality. [Frobenius.lean](HookMathlib/HookMathlib/Frobenius.lean) proves

\[
 \Delta^a F_\rho(0)=n!\chi^\rho(a)\qquad (|a|_w=n)
\]

as `recover_trace`. The theorem `frobenius_multiplicity` gives the Hom dimension using the three defining group sums. The more useful `recover_multiplicity` permits any three evaluators that agree with those sums **only on the finite grid**.

| Result | Where to look |
|---|---|
| \(\#D_n=\sum_{m=0}^n p(m)\le(n+1)p(n)\), with \(p(m)=\#\mathrm{Partition}(m)\) | `Grid`, `Partition` |
| Cached sweeps compute the prescribed characters, and the instrumented calculation gives the same table | `HookLean.row_correct`, `Work.run_table` |
| At most \((n+1)p(n)\) calls and \((n+1)p(n)n(n+1)/2\) subtractions per row | `Main` theorem `one_row` |
| At most \(n+4n\,b(n)+1\) magnitude bits in sweep entries and the difference triangles when \(|\chi|\le n!\) | `SampleBound.sweep_bits`, `SampleBound.triangle_bits` |
| Correctness with the class-sum prefix bound, and an explicit price for samples and subtractions | `Main` theorems `exact_and_bounded`, `interpolationCharge_le` |

For costs \(P\) per sample and \(S\) per subtraction the verified per-row charge is at most

\[
 p(n)(n+1)\bigl(P+\tfrac{n(n+1)}2 S\bigr).
\]

The group sum defines the required values and would be expensive to evaluate directly. [JacobiTrudi.lean](HookLean/HookLean/JacobiTrudi.lean) implements a separate candidate, proves the scaled recurrence and exact factorial identities, and checks every required grid value at \(n=3\). The general Specht–Jacobi–Trudi identity, a polynomial-cost determinant evaluator and the full cost of data structures and arithmetic remain to be verified. These qualifications matter for the claimed \(p(n)\operatorname{poly}(n)\) bit bound.

### 3. Sections 3–4 of the manuscript

- [Paired.lean](HookLean/HookLean/Paired.lean) takes Frobenius arms and legs, excluding the diagonal boxes. `Orders` proves exact permutation enumeration with inversion signs for strictly decreasing legs. `Paired.signedFormula_correct` identifies the result with the exhaustive weighted bit count for the paired equations.
- `Carry.invariant`, `Carry.exact_count` and `Carry.carry_bound` verify the digit recurrence, including signed choices at the units digit. `Products.box_exact` and `StateBound.matrix_sum_correct` identify the bounded matrix products with the same computation.
- [TreeWork.lean](HookLean/HookLean/TreeWork.lean) proves intermediate width bounds even for partial dot products, and counts \(q^3(L-1)\) multiply-accumulates for a product of \(L\ge1\) square matrices of order \(q\). Theorems `factorial_work` and `rank_work` include the \(d!e!f!\) permutation triples. Under the explicit price hypothesis \(\mathrm{price}(s)\le C s b(s)\), the balanced products have charge \(2^{O(k\log(k+1))} L\log^2(L+1)\) for \(L=b(n)\). The proof gives an explicit inequality. Constructing the leaf matrices, memory traffic, the final signed sum and implementation of fast integer multiplication are outside this model.
- [AllHooks.lean](HookLean/HookLean/AllHooks.lean) proves that the shared tree returns the same list as the \(n\) individual signed formulas in leg order. The exact number of parent tables across the \(d!e!\) pairs is \(d!e!(2^L-1)<2nd!e!\) for positive \(n\). A full implementation-level bit bound remains open.

### 4. Further results and the boundary of the formalisation

[HookPolynomial.lean](HookMathlib/HookMathlib/HookPolynomial.lean) proves Theorem 1.2's signed binomial formula **assuming** the exterior-power identity `exteriorIdentity`. The support, degree, witness bound \(d!e!(n+1)^{4de-d-e+1}\) and individual term bound \(2^{4de-1}\) are proved for the indicated combinatorial data.

[Extremal.lean](HookLean/HookLean/Extremal.lean) constructs the rank-two family for the output lower bound. Given the sufficient equality condition `EqualityCase`, the output needs at least \(\lfloor n/6\rfloor b(n)\) bits when \(n\ge28\). The general growth, flow, maximum and equality proofs and the Littlewood–Richardson appendix remain outside this project.

[Standard.lean](HookMathlib/HookMathlib/Standard.lean) constructs the rational standard representation in general degree. In [S3.lean](HookMathlib/HookMathlib/S3.lean), `interpolated`, `paired`, `dimensions` and `allHooks` identify the computed answers with actual intertwiner dimensions for the trivial, standard and sign representations. This covers every ordered triple of the three labels. The finite evaluations in these theorems use kernel reduction.

## How to audit it

The extracted project was rebuilt on Linux with the pinned third-party dependencies cached. Both `Audit.lean` files inspect transitive axiom dependencies of the imported project theorems. Together the 33 proof modules yielded 871 theorem declarations **including generated lemmas**. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The sources contain no `sorry`, `admit` or new axioms. Conditional statements expose their hypotheses in their types.

For example, put the following in `HookMathlib/Inspect.lean` and run `lake env lean Inspect.lean` from that package.

```lean
import HookMathlib
open HookLean
#check Symmetric.frobenius_multiplicity
#check Symmetric.recover_multiplicity
#check Symmetric.exact_and_bounded
#check Paired.signedFormula_correct
#check TreeWork.rank_work
#check Hooks.hook_formula
#print axioms Symmetric.S3.allHooks
```


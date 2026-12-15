# Kronecker coefficients for partitions of bounded Durfee rank

This repository contains the [manuscript](Hook_constituents/Hook_constituents.tex)
by Nicholas Coleman and Dima Pasechnik, its [computational checks](Hook_constituents/README.md),
and a Lean 4 formalisation. Start with the [index of theorem statements](HookMathlib/Inspect.lean).

The proof of [Proposition 3.1](HookMathlib/HookMathlib/ListFormula.lean)
identifies the signed array sum with the dimension of a space of maps
between **complex Specht modules**. The [binary algorithms of Theorem 1.1](HookMathlib/HookMathlib/StreamAlgorithm.lean)
compute that dimension and the full hook list. Correctness is unconditional.
The resource bounds use an explicit model of indexed bit operations. The
quasilinear multiplication estimate is an explicit hypothesis of the
fastest bound. A verified Karatsuba implementation gives an
unconditional subquadratic bound for one coefficient.

## Build and audit

Keep `HookLean` and `HookMathlib` next to each other. The former uses only
Lean and its standard library. The latter depends on the former, Mathlib
and Tau Ceti. On Linux with Git, Bash and [Elan](https://github.com/leanprover/elan)
installed, run these commands from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
bash verify.sh
```

The first build downloads the pinned repositories and the Mathlib cache
needed by the project, including imports through Tau Ceti. Allow several
GB of disk space. Both packages use **Lean 4.37.0-rc1**, the toolchain of
the pinned [Giambelli PR](https://github.com/TauCetiProject/TauCeti/pull/55484).
The [Lake configuration](HookMathlib/lakefile.toml) and [manifest](HookMathlib/lake-manifest.json)
fix [Tau Ceti at `969ab1633a`](https://github.com/TauCetiProject/TauCeti/tree/969ab1633a51254a4f92808abe758ba3d9f66d78)
and [Mathlib at `9a422c5b43`](https://github.com/leanprover-community/mathlib4/tree/9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52).

| Command from the repository root | What it checks |
|---|---|
| `bash verify.sh --core` | Standalone proofs, examples, compiled carry program and small comparisons. Works offline with Lean installed. |
| `bash verify.sh` | The core, the two external libraries' imported modules, all representation and combinatorics proofs, and both axiom audits. |
| `bash verify.sh --offline` | The same checks with the dependencies and cache already present. |
| `(cd HookMathlib && lake env lean Inspect.lean)` | Print selected statements, definitions and axiom dependencies after building. |
| `bash verify-kernels.sh` | Optional second pass on Linux after a full build. Requires Bubblewrap and access to Lake's checkers. |

The [audit](HookLean/HookLean/ProofAudit.lean) walks the two library source
directories and checks that every module was imported. It rejects new
axioms in either library. For every project declaration, including private
and generated ones, it inspects the transitive axiom dependencies. Only
`propext`, `Classical.choice` and `Quot.sound` are permitted. A placeholder
proof fails this test. The audit prints the current counts.

The optional check first runs `leanchecker` on both libraries. It then
[exports](HookMathlib/ExportProofs.lean) the project declarations and their
dependency closure for `lake check --paranoid`. The starting list omits
Lean's compiler-generated partial copies of recursive functions
(`_unsafe_rec`). It retains the total definitions and every theorem.
Dependencies are followed without filtering. The six checkers are Lean
in paranoid and default modes, lean4lean, nanoda, con-leche and con-ron.
Allow additional time, RAM and temporary storage for the export.

## Compute a coefficient or a hook list

The compiled calculator uses sparse tables. From the repository root, run

```sh
cd HookLean
lake exe carry 2,2 3,1 3,1
lake exe carry --tree 1,0/1,0 3,1 3,1
lake exe carry 3,2,1 2,0/2,0
```

The first two commands print `1` for $g((2,2),(3,1),(3,1))$, using
the digit recurrence and balanced products respectively. The third
prints `[1, 2, 4, 4, 2, 1]` for the square of $(3,2,1)$ in increasing
order of hook leg length.

* Give three partitions for one coefficient, or two for all hooks. Use
  `--tree` only with three partitions. Their sizes must agree and be positive.
* Each argument may give positive rows in weakly decreasing order, or
  two strictly decreasing lists of nonnegative arms and legs of the same
  length, separated by `/`. The coordinates exclude the diagonal boxes.
  The command line reads decimal text.
* [`Sparse.Calculator.command_iff`](HookMathlib/HookMathlib/Calculator.lean)
  characterises every successful command and the exact line printed
  before the newline. Theorems `decimal_one` and `decimal_hooks` cover
  every positive-size partition, with either notation chosen independently
  for each argument. [`CarryMain.lean`](HookLean/CarryMain.lean) prints
  the result of this [pure function](HookLean/HookLean/Calculator.lean)
  or the usage message.

The calculator [packs row sums into one natural number](HookLean/HookLean/LaneWord.lean).
Each field has a [guard bit](HookLean/HookLean/LaneMask.lean) to test for
overflow before adding a column. The [row bounds](HookLean/HookLean/LaneClip.lean)
keep the fields short even for very large targets. As soon as a row can
no longer change, the [column scan](HookLean/HookLean/LaneClose.lean)
discards states with the wrong parity. The [shared hook scan](HookLean/HookLean/LaneHooks.lean)
leaves the variable leg row open until the two children are selected.
The [balanced method](HookLean/HookLean/LaneLeaf.lean) prepares the
instructions once per digit matrix and restores the vector keys for
matrix multiplication.

The [sparse proofs](HookMathlib/HookMathlib/SparseCorrectness.lean) and
[balanced-product results](HookMathlib/HookMathlib/SparseChecks.lean)
identify the answers with complex Specht multiplicities. They include
removal of zero counts and pruning by the remaining target. The complexity
estimates below apply to the dense algorithms. No runtime or hash-table
performance guarantee is made for the CLI.

## How the main proof fits together

All names below are relative to `HookLean`. The definition
[`Young.kronecker`](HookMathlib/HookMathlib/Kronecker.lean) uses
[`Symmetric.multiplicity`](HookMathlib/HookMathlib/Multiplicity.lean) to take
$\dim_{\mathbb C}\operatorname{Hom}_{S_n}(S^\xi,S^\mu\otimes S^\nu)$.
The partitions have type `Nat.Partition n`. Their ranks and Frobenius
coordinates come from their Young diagrams.

For a direct comparison with the paper, start with
[`Young.signed_array_lists`](HookMathlib/HookMathlib/ListFormula.lean).
It states

$$
g(\mu,\nu,\xi)=\sum_R\sum_S\sum_T
\varepsilon_R\varepsilon_S\varepsilon_T N(R,S,T).
$$

* [`MarginList`](HookMathlib/HookMathlib/MarginLists.lean) retains the
  permutation $\sigma$ of the legs and the sizes $0\le k_i\le q_{\sigma(i)}$
  of the sign blocks. For rank $d$, `marginList_card` counts exactly
  $d!\prod_i(q_i+1)$ lists. In the same file, `specht_lists` is the
  character expansion in induced modules $X_R$ and `list_orbit_count`
  gives the factor $n!N(R,S,T)$ in the triple character sum.
  [`specht_list_equiv`](HookMathlib/HookMathlib/PositiveExpansion.lean)
  moves all negative summands to the Specht side and proves an
  isomorphism of the two resulting representations.
* [`signed_array_natural`](HookMathlib/HookMathlib/NaturalArrays.lean)
  takes $N$ to be the cardinality of arrays with values in $\mathbb N$.
  The plane sums imply that every entry is at most $n$, so the finite
  representation used to count the orbits keeps every admissible array.
  The equivalence `naturalAssignment` and its sign theorem apply directly
  to these natural-number arrays.
* [`signed_paired_natural`](HookMathlib/HookMathlib/NaturalSolutions.lean)
  gives Lemma 3.2 with natural numbers for all cells and slacks. For
  fixed permutations, the two equations for each pair of planes determine
  both the even margin and its slack. The bijection `fixedSolution`
  preserves the entries and the full sign by `fixedSolution_x` and
  `fixedSolution_weight`. The theorem `kronecker_paired_natural` sums
  over all three permutations, including for the empty diagrams.
* [`listAssignment`](HookMathlib/HookMathlib/ListAssignments.lean) pairs
  each admissible array and its three lists with a triple of permutations
  and an assignment satisfying the binary equations, for any positive
  width $L$ with $n<2^L$. The theorem `listAssignment_weight` checks the
  sign of every pair. In the same file, `signed_fixed_permutations` gives
  the binary form of Lemma 3.2, and `kronecker_permutation_carry` gives
  the digit recurrence summed over the three permutation groups for $n>0$.
* [`arraySum_lists`](HookMathlib/HookMathlib/ListFormula.lean) equates
  the sum in the algorithm's enumeration order with the displayed sum,
  keeping multiplicities when distinct lists give the same character.
  [`planPositions` and `planPositions_spec`](HookMathlib/HookMathlib/PlanBijection.lean)
  match each permutation to one position in the executable plan list,
  with the same coordinates and sign. The reindexing theorem
  `sumPlans_permutations` works for any integer-valued summand.

The underlying proofs are organised as follows.

1. **Signed Young expansion.** [`Young.ch_young`](HookMathlib/HookMathlib/YoungFrobenius.lean)
   proves the product formula for the Frobenius image of the signed
   colouring character by decomposing permutations into blocks. Zero-size
   blocks are allowed. Giambelli, the alternating hook expansion and
   injectivity of the characteristic give [`Young.specht_expansion`](HookMathlib/HookMathlib/SpechtExpansion.lean).
   [`Young.specht_induced_expansion`](HookMathlib/HookMathlib/YoungInductionExpansion.lean)
   expresses the same sum using traces of induced modules.
2. **Signed orbit count.** [`Young.signed_orbit_count`](HookMathlib/HookMathlib/Orbit.lean)
   groups triples of colourings by intersection array. In a sign cell
   of size at least two a [transposition cancels the stabilizer sum](HookMathlib/HookMathlib/OrbitWeight.lean).
   Every admissible orbit contributes $n!$.
   [`arrayOrbits`, `tripleStabilizerIso` and `signed_orbit_term`](HookMathlib/HookMathlib/ArrayOrbits.lean)
   give the orbit bijection, the product of symmetric groups on the
   cells and the signed contribution of each individual orbit.
   [`Young.signedYoung_orbit_count`](HookMathlib/HookMathlib/YoungInductionSums.lean)
   states the identity for the induced modules.
3. **Arrays, signs and carries.** [`Young.Arrays.recordsEquiv` and `assignmentEquiv`](HookMathlib/HookMathlib/ArrayEquiv.lean)
   recover the margins and match arrays to solutions and then to active
   bit assignments. [`slack_unique`](HookMathlib/HookMathlib/ArraySystem.lean)
   fixes every slack. [`records_weight` and `assignment_weight`](HookMathlib/HookMathlib/ArraySigns.lean)
   identify the signs, including the constant leg factor. The determinant
   signs enter with the permutations. The [direct enumeration bound](HookMathlib/HookMathlib/ArrayRecovery.lean)
   in §3.3 also follows by recovering the three omitted lines.
4. **The algorithms.** [`Young.signed_array_formula`, `signedFormula_correct`,
   `matrix_correct` and `allHooks_correct`](HookMathlib/HookMathlib/Correctness.lean)
   connect the character computation to the recurrence, matrix product
   and shared hook tree. [`Growth.signedFormula_all`](HookMathlib/HookMathlib/GrowthKronecker.lean)
   includes the empty partition. [Stored integer tables](HookMathlib/HookMathlib/Stored.lean)
   and [binary words](HookMathlib/HookMathlib/BinaryAnswers.lean) refine these computations.

The representation statements in §§2.2–2.3 also have module-level proofs.
[`Young.youngDoubleCosets` and `intersectionIso`](HookMathlib/HookMathlib/YoungDoubleCosets.lean)
identify the double cosets with intersection matrices and the stabilizer
with the product of symmetric groups on the cells. [`Young.signedYoung_tensor`
and `signedYoung_triple_tensor`](HookMathlib/HookMathlib/YoungTensor.lean)
decompose the tensor products as direct sums over matrices or arrays.
[`Young.signedYoung_hom`, `signedYoung_multiplicity` and `lr_eq_finrank`](HookMathlib/HookMathlib/RepresentationSums.lean)
give the corresponding Hom dimensions and the Littlewood–Richardson
multiplicity. `Young.restricted_equiv` gives the two-block restriction of
a complex Specht module.

[`Young.tensorHomEquiv`](HookMathlib/HookMathlib/InvariantTensors.lean)
uses self-duality to identify the intertwining maps with invariant
tensors. In the same file, `kronecker_invariants` and `list_invariants`
give the dimensions for the Specht modules and for the signed Young
modules respectively. The invariant space in a single summand of the
array decomposition has dimension one for an admissible array and zero
otherwise, by `cell_invariants`.

For §§6–7, [`Young.permWedge_induced`](HookMathlib/HookMathlib/WedgePermutation.lean)
identifies each exterior power of the permutation module with induction
of a sign line. [`Young.stdWedge_specht`](HookMathlib/HookMathlib/WedgeStandard.lean)
identifies each exterior power of the coordinate-sum-zero submodule with
the corresponding hook Specht module.
[`Young.permWedge_series`](HookMathlib/HookMathlib/WedgeHom.lean) proves
the graded Hom identity, including its top coefficient. The
[trivial and sign lines](HookMathlib/HookMathlib/WedgeLines.lean) and
[`Young.permWedge_matrix_series`](HookMathlib/HookMathlib/WedgeBlocks.lean)
give the contribution $X^{w(M)}(1+X)^{h(M)}$ of a single matrix.

## Theorem 1.1 and costs

[`Young.stream_algorithm`](HookMathlib/HookMathlib/StreamAlgorithm.lean)
states the theorem for programs of type `List Bool → List Bool × ℕ`.
One input string holds the two or three partitions. One output string
holds the answer or all $n$ answers. The second component is the charge.
`Returns.decoded` recovers the natural numbers, and `Returns.written`
bounds the physical output length by the charge.

The [encoding](HookLean/HookLean/BitStream.lean) uses two bits per
token. A word starts with `10`, each low-to-high digit $b$ is written
as `0b`, and `11` ends a list. A partition alternates arms and legs
starting at the top left diagonal box. For instance, $(2,1)$ has one
arm and one leg, both of length one, and is written `10 01 10 01 11`.
The spaces are for readability. `encoded_prefix` proves that the first
partition, its size and the remaining string are uniquely determined.
The [programs](HookLean/HookLean/StreamPrograms.lean) charge the reader
and writer, including the markers. They assume valid input.

[`Young.binary_algorithm`](HookMathlib/HookMathlib/BinaryAlgorithm.lean)
gives the underlying programs on lists of binary Frobenius coordinates.
`Input.Represents` allows either
an empty tape or a single zero bit for zero. [`Input.raw`](HookLean/HookLean/InputWord.lean)
always uses one bit. The programs [`Binary.single`, `Binary.fast` and `Binary.hooks`](HookLean/HookLean/BinaryInterface.lean)
compute the size and rank bound themselves. They return low-bit-first
unsigned digits, with one bit for zero, and a charge.

For positive $n,k$, put $b(x)=\lceil\log_2(x+1)\rceil$ for $x>0$,
$L=b(n)$ and $K=2^{A k b(k)}$. One exponent constant $A$ works for
all sizes and rank bounds for a fixed multiplication constant $C$.

| Program | Upper bound on charge | Arithmetic on counts |
|---|---|---|
| `Binary.single` | $K L^2$ | Signed additions and subtractions |
| `Binary.fast karatsuba` | $K 3^{b(L)}$ | Balanced products with the verified three-product recursion |
| `Binary.fast f` | $K L b(L)^2$ | Balanced products with `BinaryWord.FastMultiplier f C` |
| `Binary.hooks` | $K n L$ | Shared digit prefixes, signed additions and subtractions |

The corresponding `BitStream` programs have these same bounds with a possibly
larger $A$. [`stream_machine`, `stream_schoolbook` and `stream_list_optimal`](HookMathlib/HookMathlib/StreamCosts.lean)
give the two balanced multiplication options and Corollary 1.5 for the
encoded strings. For $n\ge 28$ there is a rank-two example whose output
string has at least $nL/4$ bits.

The [explicit state bounds](HookMathlib/HookMathlib/BoxAlgorithm.lean)
retain the actual ranks $d,e,f$. Write $B(k)=2^{36}k^{10}$. Including
normalisation and output, `Young.binary_single_boxes` bounds the charge by

$$d!e!f!\,(16k^2)^{2(d+e+f)} B(k) L^2.$$

For the entire list, `Young.binary_hooks_boxes` gives

$$d!e!\,(16k^2)^{2(d+e+1)} B(k) nL.$$

The [multiplication contract](HookLean/HookLean/BinaryMultiply.lean)
requires the low $s$ bits of the signed product for every $s>0$ at a
charge of at most $C s b(s)$. It is an explicit hypothesis of the
faster estimate. A verified shift-and-add multiplier satisfies the
correctness contract with price $20s^2$. For this concrete multiplier,
[`Young.binary_schoolbook_algorithm`](HookMathlib/HookMathlib/Schoolbook.lean)
proves correctness and an unconditional $K L^2$ charge bound for the
balanced algorithm. The [sum of squared block lengths](HookLean/HookLean/QuadraticTree.lean)
is at most $3L^2$, including odd splits. The project does not implement
a quasilinear multiplier.

The [Karatsuba multiplier](HookLean/HookLean/Karatsuba.lean) pads its
operands to $2^d+2$ bits. Each recursive call gets exactly $2^{d-1}+2$
bits, allowing a carry in the sum of two halves. The
[scalar recursion](HookLean/HookLean/KaratsubaRec.lean) and
[matrix tree](HookLean/HookLean/KaratsubaTree.lean) give a bound of
$K 3^{b(L)}$, of order $K L^{\log_2 3}$.
[`Young.stream_karatsuba` and `stream_subquadratic`](HookMathlib/HookMathlib/Karatsuba.lean)
prove the charge bound on a single binary string and its uniform
little-o consequence. For fixed rank bound and any positive integer
$B$, the total charge is eventually less than $L^2/B$ for every triple.
This result supplements the two estimates in Theorem 1.1(i).

[`Young.binary_machine_algorithm`](HookMathlib/HookMathlib/MachineAlgorithm.lean)
gives the same three bounds with the paper's ceiling logarithms. Its
[scalar hypothesis](HookLean/HookLean/MachineMultiply.lean) is about the
ordinary unsigned product of two $s$-bit natural numbers in at most
$C s b(s)$ transitions of one [deterministic multitape machine](HookLean/HookLean/BitMachine.lean).
Every transition reads and writes one symbol per tape and moves each
head by at most one cell. The [low-half proof](HookLean/HookLean/UnsignedProduct.lean)
shows why no extra sign assumptions are needed. The machine is an
explicit parameter only for multiplication. The rest of the algorithm
uses a bit model with sequential scans and indexed operations on
small working arrays.

All three programs read the target digits in sequence. The
[transpose](HookLean/HookLean/DigitStream.lean) merges one row at a time.
For $m\le 6k$ rows its charge is at most $16(m+1)^2L$, included in
setup. The current column contains $m$ bits. A hook level shares the
column across all its nodes, and a digit matrix shares it across all
its starting states. No indexed access by digit position is needed.

The [carry reader](HookLean/HookLean/Forward.lean) serves $r$ requests
from a table of $Q$ words in at most $Q+r$ iterations. The [order
proof](HookLean/HookLean/RadixOrder.lean) covers lifting a table, shifting
a copy under the column guard, and both parity selections. The
[update](HookLean/HookLean/ForwardAdd.lean) adds or subtracts corresponding
words in order. The [shared budget](HookLean/HookLean/SystemStore.lean)
allows each child to scan the entire temporary table, including skipped
entries. This keeps the time per temporary state polynomial in the rank
and linear in the bit length for the direct and hook-list algorithms.

The [matrix reader](HookLean/HookLean/PackedMul.lean) scans columns,
then words within a column, using a [binary countdown](HookLean/HookLean/TapeRead.lean).
Its additional cost depends on the address bound $W=24k+15k b(k)+1$.
Both dimensions are at most $2^W$, so the [larger rank factor](HookLean/HookLean/RankFactor.lean)
still fits $K$. The root answer is the first word of the first column.

The [bit model](HookLean/HookLean/BitModel.lean) assigns prices to
binary string, sequential access and local indexed operations. It includes [input normalisation](HookLean/HookLean/Input.lean),
[permutation plans](HookLean/HookLean/PlanWork.lean), [address widths, transfers and guards](HookLean/HookLean/SystemPrices.lean),
[digit updates](HookLean/HookLean/SystemRun.lean), [matrix access and splitting](HookLean/HookLean/BinaryAccess.lean),
[signed arithmetic](HookLean/HookLean/BinaryAdd.lean) and [output formatting](HookLean/HookLean/Output.lean).
The proofs bound these charges. They make no claim about Lean compiler
costs, physical memory layout, a Turing-machine simulation or Python code.

[`Young.input_size`](HookMathlib/HookMathlib/BinaryOptimal.lean) bounds a
single input including its end markers between $L$ and $4kL$ bits.
[`Binary.width_cubic`](HookLean/HookLean/BinaryLimits.lean) bounds the
signed working width by $19k^3 L$. The lower bounds count actual output
digits. For $k\ge2$ and $n\ge28$ a rank-two family requires at least
$nL/8$ bits for the list.

## Other results in the paper

| Statement | Lean entry points |
|---|---|
| Two-row example in §1.1 | [`TwoRow.kronecker_shape`, `output_bits`](HookMathlib/HookMathlib/TwoRow.lean) |
| Theorem 1.2, hook polynomial and both bounds | [`Young.exterior_identity`, `hook_polynomial`, `hook_formula`, `hook_formula_bounds`](HookMathlib/HookMathlib/HookFormula.lean) |
| Corner formula in §1.3 | [`Young.corner_one`, `corner_two`](HookMathlib/HookMathlib/CornerFormula.lean), from [simultaneous strip removals](HookMathlib/HookMathlib/CornerSubsets.lean) |
| Rank-one case in §1.3 | [`Young.three_hooks`, `maximum_one`](HookMathlib/HookMathlib/ThreeHooks.lean). The multiplicity is one exactly when the leg lengths satisfy the triangle inequalities and sum to at most $2(n-1)$. |
| Theorem 1.3, order of the maximum | [`Young.maximum_order`](HookMathlib/HookMathlib/Maximum.lean), using [upper](HookMathlib/HookMathlib/FlowUpper.lean) and [lower](HookMathlib/HookMathlib/FlowLower.lean) flow counts |
| Quartic in §1.3 | [`Extremal.Q_initial`, `Q_piece` and `Q_quasiperiod_iff`](HookMathlib/HookMathlib/QuarticPeriod.lean). The least positive quasiperiod is four, even after discarding any finite initial segment. |
| Theorem 1.4 and Proposition 1.6, exact threshold, equality pairs and first deficit | [`Young.quartic_maximum`, `quartic_equality`, `first_beyond`](HookMathlib/HookMathlib/Equality.lean) |
| Corollary 1.5, optimal order of hook-list cost | [`Young.binary_list_optimal`](HookMathlib/HookMathlib/BinaryOptimal.lean) |
| Corollary 5.1, rank of a constituent | [`Young.rank_bound`](HookMathlib/HookMathlib/Rank.lean) |
| Theorem 5.3, eventual quasipolynomiality without the positivity assumptions in Conjecture 5.2 | [`Growth.family_qp`](HookMathlib/HookMathlib/GrowthKronecker.lean) |
| Proposition 6.1, row algorithm | [`RowDP.proposition_rowdp`](HookMathlib/HookMathlib/RowDP.lean), with the [coefficient arithmetic model](HookMathlib/HookMathlib/RowDPCost.lean) |
| Lemma 7.1, restriction | [`Young.hookPair_lr`, `hookPair_skew`](HookMathlib/HookMathlib/Restriction.lean) |
| Proposition 7.2, positive flow counts and generating functions | [`Young.hook_flow`, `hook_flow_self`](HookMathlib/HookMathlib/RestrictionFlows.lean), [series and truncated products](HookMathlib/HookMathlib/FlowSeries.lean) |
| Lemma 7.3, half-size bounds | [`Young.skew_half`, `Young.IsFlow.half`](HookMathlib/HookMathlib/RestrictionHalf.lean) |
| Lemma 8.1, injective enlargement | [`Semigroup.monotone`](HookMathlib/HookMathlib/Semigroup.lean), [`Young.enlarge_injective`, `enlarge_separated`, `enlarge_mono`](HookMathlib/HookMathlib/Enlarge.lean) |
| Proposition 9.1, strict maximum at zero excess | [`Young.FlowSeries.extract_strict`](HookMathlib/HookMathlib/FlowSeriesSquare.lean), [`Young.Torus.rank_strict` and `rank_max_iff`](HookMathlib/HookMathlib/SquareMultiplicity.lean), [rational forms for the two series](HookMathlib/HookMathlib/FlowSeriesRational.lean) |
| §10 example at size 64 | [`Young.example_64`](HookMathlib/HookMathlib/Equality.lean), [subdiagram counts](HookMathlib/HookMathlib/DoubleExample.lean) |
| Propositions A.1 and A.2, Littlewood–Richardson coefficients and dimension ratios | [`Appendix.padding`, `cubic`](HookMathlib/HookMathlib/Appendix.lean), [padding asymptotic](HookMathlib/HookMathlib/AppendixEquivalent.lean), [cubic bounds](HookMathlib/HookMathlib/AppendixCubic.lean) |

The worked examples include [all five matrices for the square of $(2,1)$](HookMathlib/HookMathlib/MatrixExample.lean),
the [first-digit cancellation for any odd target](HookLean/HookLean/CarryExample.lean),
and the [diagram, padding and tableau examples](HookMathlib/HookMathlib/PaperExamples.lean).

In §9.1 the three factors of $\mathrm{SL}_2(\mathbb C)^3$ act on their own
[standard modules](HookMathlib/HookMathlib/SquareModule.lean) $U,V,W$.
In degree $j$, [`Graded.piece`](HookMathlib/HookMathlib/GradedCharacter.lean)
forms the direct sum over $a+b=j$ of

$$\operatorname{Sym}^a(U\otimes V\otimes W)\otimes
  \bigwedge^b(\operatorname{Sym}^2 U\oplus\operatorname{Sym}^2 V\oplus\mathbb C).$$

[`Young.Torus.graded_character`](HookMathlib/HookMathlib/SquareTorus.lean)
identifies the trace series on the diagonal subgroup with $\Phi_2$ under
the stated change of coordinates. A [common eigenbasis](HookMathlib/HookMathlib/CommonBasis.lean)
and [independence of characters](HookMathlib/HookMathlib/TraceWeights.lean)
give [`weight_coefficient`](HookMathlib/HookMathlib/SquareMultiplicity.lean),
the dimension of each joint eigenspace. The strict comparison uses
[integer flow counts](HookMathlib/HookMathlib/DoubleStrict.lean) and
[symmetric chains](HookMathlib/HookMathlib/DoubleChains.lean).
The project does not formalise the literature survey or every intermediate
identity in alternative derivations.

## Separate character-table algorithm

[`Symmetric.class_formula`](HookMathlib/HookMathlib/CharacterRow.lean)
proves the class sum for finite-dimensional representations of $S_n$
over a field of characteristic zero. The cycle index includes the fixed
points. For a cycle multiplicity vector $a$, write $|a|_w=\sum_i i a_i$.
The mixed difference of
$F_\rho(x)=\sum_g\chi^\rho(g)\prod_i (i x_i)^{a_i(g)}$
at zero is $n!\chi^\rho(a)$ when $|a|_w=n$.
[`Symmetric.recover_multiplicity`](HookMathlib/HookMathlib/Frobenius.lean)
needs sample agreement only on the finite grid $|a|_w\le n$.

[`JT.sample_eq_frobenius`, `row_specht` and `fromSamples_kronecker`](HookMathlib/HookMathlib/ExpansionJT.lean)
verify the integer Jacobi–Trudi evaluator, the full character row and the
class-sum algorithm for arbitrary partitions. [`Symmetric.one_row` and
`interpolationCharge_le`](HookMathlib/HookMathlib/Main.lean) give per-row
charge at most $p(n)(n+1)(P+n(n+1)S/2)$ at prices $P$ per sample and $S$
per subtraction. The sweep and class-sum numerator prefixes have respective
magnitude bounds of $n+4nL+1$ and $4nL$ bits for positive $n$.
The [example evaluator](HookLean/HookLean/JacobiTrudi.lean) uses Laplace
expansion. A polynomial bit cost for computing one determinant and a full
$p(n)\operatorname{poly}(n)$ bound for this separate algorithm are outside
these results.

## Numerical cross-checks

With Python 3.10 or newer, run the following in `HookLean` after building.

```sh
lake env lean --run Compute.lean 2,2 3,1 3,1
lake env lean --run CheckMultiply.lean
python3 check_rows.py
python3 check_sparse.py
```

The first command prints `1` by interpolation. The second checks 1,454
signed and unsigned products, including word widths around powers of two.
The row test compares all
3,582 character entries through size ten to a Murnaghan–Nakayama recursion.
The sparse test compares the compiled calculator with independent character
inner products for 1,100 unordered triples and 1,461 hook values through
size seven. It also checks balanced products, malformed inputs and the
large two-row examples with $s=2^{128}+3$ and $s=2^{1000}+3$. Use
`--through 8` to check 3,124 triples and 3,485 hook values through size eight.
The longer runs below check every unordered triple in **both**
single-coefficient modes. Through size nine this covers 8,084 triples
and 7,670 hook values. Through size ten the totals are 21,328 triples and
16,700 hook values. Adjust the number of parallel calculator processes
with `--jobs`.

```sh
python3 check_sparse.py --through 9 --tree-through 9 --jobs 5
python3 check_sparse.py --through 10 --tree-through 10 --jobs 5
```

These tests compare the exact output lines with values computed
independently of Lean's proof checking.

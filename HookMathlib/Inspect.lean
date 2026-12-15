import HookMathlib

/-!
# Reader's guide to the statements

Run `lake env lean Inspect.lean` in HookMathlib, or open this file in
the editor and follow a declaration to its definition. For exhaustive
coverage and axiom checks, see Audit.lean.
-/

open HookLean

-- Representation-theoretic definition used throughout
#print Young.kronecker
#print Symmetric.multiplicity
#print Young.axis
#print Young.rank
#check Young.specht_product_sum
#check Young.symmetric_self_dual
#check Young.tensorHomEquiv
#check Young.kronecker_invariants

-- Young subgroups, intersection matrices and restriction
#check Young.stableFrobenius_inductionProduct
#check Young.lr_eq_finrank
#check Young.restricted_equiv
#check Young.matrix_orbit_iff
#check Young.youngDoubleCosets
#check Young.intersectionIso
#check Young.signedYoung_tensor
#check Young.signedYoung_hom
#check Young.signedYoung_triple_tensor
#check Young.signedYoung_multiplicity

-- Signed characters and arrays, Proposition 3.1 and Lemma 3.2
#print Young.MarginList
#print Young.epsilon
#print Young.listModule
#print Young.arrayNumber
#check Young.marginList_card
#check Young.specht_lists
#check Young.epsilon_cases
#check Young.specht_list_equiv
#check Young.list_orbit_count
#check Young.signedYoung_invariants
#check Young.cell_invariants
#check Young.list_invariants
#check Young.signed_array_lists
#check Young.planPositions
#check Young.planPositions_spec
#check Young.sumPlans_permutations
#check Young.arraySum_lists
#print Young.NaturalArray
#check Young.entry_le_total
#check Young.naturalEquiv
#check Young.arrayNumber_natural
#check Young.signed_array_natural
#check Young.naturalAssignment
#check Young.naturalAssignment_weight
#print Young.Arrays.NaturalSolution
#check Young.Arrays.NaturalSolution.slack_eq
#check Young.Arrays.NaturalSolution.ext
#check Young.Arrays.naturalRecords
#check Young.Arrays.naturalRecords_weight
#check Young.Arrays.naturalWords
#check Young.Arrays.naturalWords_x
#check Young.Arrays.naturalWords_slack
#check Young.Arrays.naturalWords_weight
#check Young.fixedSolution
#check Young.fixedSolution_x
#check Young.fixedSolution_weight
#check Young.signed_paired_natural
#check Young.kronecker_paired_natural
#check Young.fixed_carry_natural
#check Young.Arrays.sign_card
#check Young.listAssignment
#check Young.listAssignment_weight
#check Young.signed_fixed_permutations
#check Young.kronecker_assignments
#check Young.fixed_carry
#check Young.kronecker_permutation_carry
#check Young.ch_young
#check Young.specht_expansion
#check Young.specht_induced_expansion
#check Young.signed_burnside
#check Young.array_orbit_iff
#check Young.arrayOrbits
#check Young.tripleStabilizerIso
#check Young.array_orbit_size
#check Young.signed_orbit_term
#check Young.allowedOrbitEquiv
#check Young.allowed_orbit_count
#check Young.signed_orbit_count
#check Young.signedYoung_orbit_count
#check Young.signed_array_formula
#check Young.Arrays.slack_unique
#check Young.Arrays.recordsEquiv
#check Young.Arrays.records_weight
#check Young.Arrays.assignmentEquiv
#check Young.Arrays.assignment_weight
#check Young.Arrays.candidate_card
#check Young.Arrays.enumeration_bound

-- Theorem 1.1, from the digit recurrence to the binary interface
#check Young.contribution_eq
#check Young.signedFormula_correct
#check Growth.signedFormula_all
#check Young.matrix_correct
#check Young.allHooks_correct
#check Young.stored_single
#check Young.stored_hooks
#print Input.Represents
#check Input.word_iff
#check Input.represents_raw
#check Packed.Bits.Stream.jobs_eq
#check Packed.Bits.Stream.columns_cost
#check Packed.Bits.stream_setup_le
#check BitModel.Index.Forward.readMany_spec
#check BitModel.Index.Forward.pad_order
#check BitModel.Index.Forward.shifted_order
#check BitModel.Index.Forward.parity_order
#check BitModel.Index.Forward.route_spec
#check BitModel.Index.update_bound
#check BitModel.Index.prepare_refines
#check BitModel.Index.seek_spec
#check BinaryWord.readMatrix_eq
#check BitModel.Index.summand_access_le
#check BitModel.Index.firstWord_eq
#check BitModel.base_rank
#check Binary.digits_decode
#print BinaryWord.Contract
#print BinaryWord.FastMultiplier
#check BinaryWord.schoolbook_contract
#check BinaryWord.Karatsuba.multiply_spec
#check BinaryWord.Karatsuba.full_contract
#check BinaryWord.karatsuba_contract
#check TreeWork.compute_kara
#check TreeWork.kara_subquadratic
#check BinaryWord.unsigned_prefix
#print BitMachine.Machine.Multiplies
#print BitMachine.Machine.Fast
#check BitMachine.Machine.Fast.contract
#check Young.binary_schoolbook
#check Young.binary_schoolbook_algorithm
#check Young.binary_karatsuba_algorithm
#check Young.input_size
#check Young.bits_eq_clog
#check Young.binary_single_boxes
#check Young.binary_hooks_boxes
#check Young.binary_algorithm
#check Young.binary_machine_correct
#check Young.binary_machine_algorithm
#check TwoRow.kronecker_shape
#check Young.binary_single_lower
#check Young.binary_list_optimal

-- The same programs with all boundaries encoded in a single bit string
#print Young.encoded
#print Young.Returns
#check BitStream.scan_write
#check BitStream.read_partition
#check BitStream.read_answers
#check Young.encoded_prefix
#check Young.encoded_length
#check Young.Returns.decoded
#check Young.stream_single
#check Young.stream_fast
#check Young.stream_hooks
#check Young.stream_algorithm
#check Young.stream_machine
#check Young.stream_schoolbook
#check Young.stream_karatsuba
#check Young.stream_subquadratic
#check Young.stream_list_optimal

-- Theorems 1.2 and 5.3, Corollary 5.1 and Proposition 6.1
#check Young.permRep_split
#check Young.permWedge_induced
#check Young.stdWedge_specht
#check Young.stdWedge_kronecker
#check Young.permWedge_hom
#check Young.permWedge_series
#check Young.permWedge_trivial_series
#check Young.permWedge_sign_series
#check Young.permWedge_signed_series
#check Young.permWedge_matrix_series
#check Young.exterior_identity
#check Young.hook_polynomial
#check Young.hook_formula
#check Young.hook_formula_bounds
#check Young.kronecker_hook_reverse
#check Young.rank_bound
#check Growth.family_qp
#check RowDP.proposition_rowdp

-- Sections 7 to 10, Theorems 1.3 and 1.4 and Proposition 1.6
#check Young.hookPair_lr
#check Young.hookPair_skew
#check Young.count_corner_subsets
#check Young.lr_row_column
#check Young.corner_one
#check Young.corner_two
#print Young.Triangle
#check Young.three_hooks
#check Young.maximum_one
#check Young.hook_flow
#check Young.hook_flow_self
#check Young.hook_flow_series
#check Young.hook_flow_poly
#check Young.skew_half
#check Young.IsFlow.half
#check HookLean.Semigroup.monotone
#check Young.enlarge_injective
#check Young.enlarge_separated
#check Young.enlarge_mono
#check Young.Flow.card_upper
#check Young.Flow.card_lower
#check Young.maximum_order
#print Young.Torus.symGenerators
#print Young.Torus.extGenerators
#print Graded.piece
#check Young.Torus.graded_character
#check Young.Torus.degree_character
#check Young.Torus.mem_joint
#check Young.Torus.weight_coefficient
#check Young.Torus.weight_parity
#check Young.Torus.divergence_spec
#check Young.Torus.odd_rank
#check Young.Torus.central_rank
#check Young.Torus.rank_strict
#check Young.Torus.rank_max_iff
#check Young.FlowSeries.F_zero
#check Young.FlowSeries.F_one
#check Young.zero_flow_card
#check Young.strict_flow_card
#print Extremal.Q
#check Extremal.Q_exact
#check Extremal.Q_initial
#check Extremal.Q_piece
#check Extremal.Q_quasipolynomial
#check Extremal.Q_quasiperiod_iff
#check Young.FlowSeries.coeff_F_zero
#check Young.quartic_maximum
#check Young.quartic_equality
#check Young.first_beyond
#check Young.example_64
#check Young.subdiagrams_twenty
#check Young.subdiagrams_twenty_one

-- Propositions A.1 and A.2
#check Appendix.lr_le_ratio
#check Appendix.padding
#check Appendix.pad_exponent_limit
#check Appendix.pad_equivalent
#check Appendix.cubic
#check Appendix.cubic_theta

-- Examples and figures
#check Young.hooks_twoOne
#check Hooks.Example.exhaustive
#check Hooks.Example.statistics
#check Hooks.Example.signed_sum
#check Hooks.Example.hook_polynomial_twoOne
#check Young.figure_one
#check Carry.toy_scan
#check Carry.toy_odd
#check Appendix.rows_padded
#check Appendix.padding_example
#check Appendix.filling_example

-- Separate algorithms and the calculator
#check Symmetric.class_formula
#check Symmetric.exact_and_bounded
#check JT.sample_eq_frobenius
#check JT.row_specht
#check JT.fromSamples_kronecker
#check JT.compute
#check Sparse.parsed_single
#check Sparse.parsed_hooks
#check Sparse.single_eq_jacobi_trudi
#check Sparse.large_examples
#check Sparse.Lanes.unpack_pack
#check Sparse.Lanes.guard_eq
#check Sparse.Lanes.columns_agree
#check Sparse.Lanes.digits_zero
#check Sparse.Lanes.legs_eq
#check Sparse.Lanes.leaf_agrees
#check Sparse.Lanes.single_eq_vector
#check Sparse.Lanes.hooks_eq_vector
#check Sparse.Calculator.parse_input
#check Sparse.Calculator.decimal_one
#check Sparse.Calculator.decimal_hooks
#print Sparse.Calculator.Answer
#check Sparse.Calculator.command_iff

#print axioms Sparse.Calculator.command_iff
#print axioms Young.planPositions_spec
#print axioms Young.sumPlans_permutations
#print axioms Young.signed_orbit_term
#print axioms Young.allowed_orbit_count
#print axioms Young.signedFormula_correct
#print axioms Young.specht_list_equiv
#print axioms Young.kronecker_invariants
#print axioms Young.cell_invariants
#print axioms Young.signed_array_natural
#print axioms Young.signed_paired_natural
#print axioms Young.kronecker_paired_natural
#print axioms Young.naturalAssignment_weight
#print axioms Young.signed_array_lists
#print axioms Young.listAssignment_weight
#print axioms Young.kronecker_permutation_carry
#print axioms Young.signed_array_formula
#print axioms Young.binary_single_boxes
#print axioms Young.binary_hooks_boxes
#print axioms Young.binary_algorithm
#print axioms Young.binary_machine_algorithm
#print axioms Young.stream_algorithm
#print axioms Young.stream_machine
#print axioms Young.stream_schoolbook
#print axioms Young.stream_karatsuba
#print axioms Young.stream_subquadratic
#print axioms Young.stream_list_optimal
#print axioms Young.Torus.graded_character
#print axioms Young.Torus.weight_coefficient
#print axioms Young.Torus.rank_max_iff
#print axioms Extremal.Q_quasiperiod_iff
#print axioms Young.quartic_equality
#print axioms Appendix.cubic

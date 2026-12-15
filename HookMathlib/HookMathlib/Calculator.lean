import HookLean.Calculator
import HookMathlib.SparseChecks

/-!
# Decimal commands and complex Specht multiplicities

Each input partition may independently use rows or Frobenius
coordinates. The success relation describes all accepted commands
and the exact line printed by each one, before the final newline.
-/

noncomputable section
namespace HookLean.Sparse.Calculator
open Young Paired YoungDiagram

variable {n : ℕ}

private theorem adjacent {a : List ℕ} (h : a.Pairwise (· ≥ ·)) :
    (a.zip a.tail).all (fun p => p.1 ≥ p.2) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    cases xs with
    | nil => rfl
    | cons y ys =>
      specialize ih ht
      have hxy := hx y List.mem_cons_self
      simpa only [List.tail_cons, List.zip_cons_cons, List.all_cons, hxy,
        decide_true, Bool.true_and] using ih

theorem valid_lens (μ : n.Partition) (hn : 0 < n) :
    validRows (ofPartition μ).rowLens := by
  have he : (ofPartition μ).rowLens ≠ [] := by
    intro h
    have hs := (ofPartition μ).sum_rowLens_eq_card
    rw [h, List.sum_nil, card_ofPartition] at hs
    omega
  simp only [validRows, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨⟨he, List.all_eq_true.mpr ?_⟩, adjacent (ofPartition μ).rowLens_sorted.pairwise⟩
  exact fun x hx => decide_eq_true ((ofPartition μ).pos_of_mem_rowLens _ hx)

/-- Select the row notation with `true` and Frobenius notation with `false`. -/
def input (μ : n.Partition) (rows : Bool) : String :=
  if rows then numbers (ofPartition μ).rowLens else coordinates (Young.axis μ)

theorem parse_input (μ : n.Partition) (hn : 0 < n) (rows : Bool) :
    parse (input μ rows) = some (Young.axis μ) := by
  cases rows
  · exact parse_coordinates _ (valid_axis μ hn)
  · exact (parse_numbers _ (valid_lens μ hn)).trans (congrArg some (fromRows_axis μ))

def hookLine (μ ν : n.Partition) : String :=
  listText (List.ofFn fun i : Fin n => (kronecker μ ν (hookPartition n i i.isLt) : ℤ))

theorem one_parsed (μ ν ξ : n.Partition) (tree : Bool) {s t u : String}
    (hs : parse s = some (Young.axis μ)) (ht : parse t = some (Young.axis ν))
    (hu : parse u = some (Young.axis ξ)) :
    command (triple tree s t u) = some (kronecker μ ν ξ : ℤ).repr := by
  simp [command_triple, one, hs, ht, hu, size_axis, guard, Lanes.single_eq_vector,
    single_correct, balanced_correct]

theorem all_parsed (μ ν : n.Partition) (hn : 0 < n) {s t : String}
    (hs : parse s = some (Young.axis μ)) (ht : parse t = some (Young.axis ν)) :
    command [s,t] = some (hookLine μ ν) := by
  simp [command_pair, all, hs, ht, size_axis, guard, Lanes.hooks_eq_vector,
    hooks_correct μ ν hn, hookLine]

theorem decimal_one (μ ν ξ : n.Partition) (hn : 0 < n) (tree a b c : Bool) :
    command (triple tree (input μ a) (input ν b) (input ξ c)) =
      some (kronecker μ ν ξ : ℤ).repr :=
  one_parsed _ _ _ tree (parse_input μ hn a) (parse_input ν hn b) (parse_input ξ hn c)

theorem decimal_hooks (μ ν : n.Partition) (hn : 0 < n) (a b : Bool) :
    command [input μ a, input ν b] = some (hookLine μ ν) :=
  all_parsed _ _ hn (parse_input μ hn a) (parse_input ν hn b)

/-- A successful request, phrased using the input partitions and the
dimension of the complex intertwiner space only. -/
inductive Answer : List String → String → Prop
  | scalar {n : ℕ} (μ ν ξ : n.Partition) (hn : 0 < n) (tree : Bool) {s t u : String}
      (hs : parse s = some (Young.axis μ)) (ht : parse t = some (Young.axis ν))
      (hu : parse u = some (Young.axis ξ)) :
      Answer (triple tree s t u) (kronecker μ ν ξ : ℤ).repr
  | row {n : ℕ} (μ ν : n.Partition) (hn : 0 < n) {s t : String}
      (hs : parse s = some (Young.axis μ)) (ht : parse t = some (Young.axis ν)) :
      Answer [s,t] (hookLine μ ν)

private theorem one_sound (tree : Bool) (s t u line : String)
    (h : one tree s t u = some line) : Answer (triple tree s t u) line := by
  simp [one, guard, Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,b,hb,c,hc,⟨hab,hac⟩,rfl⟩ := h
  obtain ⟨μ,ν,ξ,hm,hn,hx,hd,ht⟩ := parsed_single ha hb hc hab hac
  rw [Lanes.single_eq_vector, hd, ht, ite_self]
  exact Answer.scalar μ ν ξ (valid_pos _ (parse_valid ha)) tree
    (by rw [hm,ha]) (by rw [hn,hb]) (by rw [hx,hc])

private theorem all_sound (s t line : String)
    (h : all s t = some line) : Answer [s,t] line := by
  simp [all, guard, Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := h
  obtain ⟨μ,ν,hm,hn,hr⟩ := parsed_hooks ha hb hab
  rw [Lanes.hooks_eq_vector, hr]
  exact Answer.row μ ν (valid_pos _ (parse_valid ha)) (by rw [hm,ha]) (by rw [hn,hb])

theorem command_iff (args : List String) (line : String) :
    command args = some line ↔ Answer args line := by
  constructor
  · intro h
    unfold command at h
    split at h
    · exact all_sound _ _ _ h
    · exact one_sound false _ _ _ _ h
    · exact one_sound true _ _ _ _ h
    · contradiction
  · intro h
    cases h with
    | scalar μ ν ξ _ tree hs ht hu => exact one_parsed μ ν ξ tree hs ht hu
    | row μ ν hn hs ht => exact all_parsed μ ν hn hs ht

end HookLean.Sparse.Calculator

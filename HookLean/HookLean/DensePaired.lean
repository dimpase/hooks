import HookLean.DenseCarry
import HookLean.StateBound
import HookLean.AllHooks

/-!
# The paired algorithms using stored carry tables

The rank bound `k` determines the side `8*k^2` of the carry box. Signs
are applied by inspecting parity and negating as necessary. In particular
no power with a large leg length as exponent is computed.
-/

namespace HookLean.Dense

open Paired

def withSign (e : Nat) (x : Int) : Int := if e % 2 = 0 then x else -x

theorem withSign_eq (e : Nat) (x : Int) : withSign e x = (-1 : Int)^e * x := by
  have h : (-1 : Int)^e = (-1 : Int)^(e%2) := by
    conv => lhs; rw [← Nat.mod_add_div e 2]
    rw [Int.pow_add, Int.pow_mul, show (-1 : Int)^2 = 1 by decide, Int.one_pow, Int.mul_one]
  rw [h, withSign]
  split
  next hz => simp [hz]
  next hz => simp [show e%2 = 1 by omega]

def contribution (k : Nat) (a b c : Axis) (n : Nat) : Int :=
  withSign ((a ++ b ++ c).map Prod.snd).sum
    (value (8*k^2) (system a.length b.length c.length) (rhs a b c) (n.log2+1))

abbrev PlanTriple := (Nat × Axis) × (Nat × Axis) × (Nat × Axis)

def signedTerm (k n : Nat) (p : PlanTriple) : Int :=
  withSign (p.1.1 + p.2.1.1 + p.2.2.1) (contribution k p.1.2 p.2.1.2 p.2.2.2 n)

def signedFormula (k : Nat) (a b c : Axis) (n : Nat) : Int :=
  ((pairs (plans a) (pairs (plans b) (plans c))).map (signedTerm k n)).sum

theorem contribution_correct (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    contribution k a b c n = Paired.contribution a b c n := by
  rw [contribution, withSign_eq, value_correct _ (StateBound.width_pos hk) _
    (StateBound.paired_row_bound _ _ _ k hk hd he hf)]
  rfl

theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ pairs xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,hy⟩

theorem signedFormula_correct (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    signedFormula k a b c n = Paired.signedFormula a b c n := by
  unfold signedFormula Paired.signedFormula sumPlans
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hx,hyz⟩ := mem_pairs hp
  obtain ⟨hy,hz⟩ := mem_pairs hyz
  rw [signedTerm, withSign_eq, contribution_correct k hk _ _ _
    (Nat.le_trans (Nat.le_of_eq (StateBound.plan_rank hx)) hd)
    (Nat.le_trans (Nat.le_of_eq (StateBound.plan_rank hy)) he)
    (Nat.le_trans (Nat.le_of_eq (StateBound.plan_rank hz)) hf)]

/-! ### All hooks by shared digit prefixes -/

def hooks (k : Nat) (a b : Axis) (n : Nat) : List Int :=
  List.zipWith (fun t v => withSign ((a ++ b ++ hook n t).map Prod.snd).sum v) (List.range n)
    (allLegs (8*k^2) (system a.length b.length 1) (rhs a b (hook n 0))
      (lastRow a b) (n.log2+1) n)

def addRow (k n : Nat) (p : PlanPair) (acc : List Int) : List Int :=
  List.zipWith (fun x y => withSign (p.1.1 + p.2.1) x + y) (hooks k p.1.2 p.2.2 n) acc

def batch (k : Nat) (ps : List PlanPair) (n : Nat) : List Int :=
  ps.foldr (addRow k n) (List.replicate n 0)

def allHooks (k : Nat) (a b : Axis) (n : Nat) : List Int :=
  batch k (pairs (plans a) (plans b)) n

theorem hooks_correct (k : Nat) (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    hooks k a b n = Paired.hooks a b n := by
  rw [hooks, allLegs_correct _ (StateBound.width_pos hk) _
    (StateBound.paired_row_bound _ _ _ k hk hd he hk)]
  simp only [withSign_eq, Paired.hooks, phase]

theorem batch_correct (k : Nat) (hk : 0 < k) (ps : List PlanPair)
    (h : ∀ p ∈ ps, p.1.2.length ≤ k ∧ p.2.2.length ≤ k) (n : Nat) :
    batch k ps n = Paired.batch ps n := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,hq⟩ := h p List.mem_cons_self
    change addRow k n p (batch k ps n) = Paired.addRow n p (Paired.batch ps n)
    rw [addRow, hooks_correct k hk _ _ hp hq, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [Paired.addRow, withSign_eq]

theorem allHooks_correct (k : Nat) (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    allHooks k a b n = Paired.allHooks a b n := by
  apply batch_correct k hk
  intro p hp
  obtain ⟨hx,hy⟩ := mem_pairs hp
  rw [StateBound.plan_rank hx, StateBound.plan_rank hy]
  exact ⟨hd,he⟩

end HookLean.Dense

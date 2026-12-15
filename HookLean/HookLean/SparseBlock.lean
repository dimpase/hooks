import HookLean.SparseMatrix

/-!
# Linear action of a consecutive block of digits

The induction is local to the decreasing target boxes. For composition
one needs correctness of the second block only for the incoming unit
vectors that occur in columns of the first block.
-/

namespace HookLean.Sparse
open Carry Std

variable {m : Nat}

private theorem update_weighted (v : Column m) (xs : List (Key m × Int))
    (F : Key m → Table m) :
    update 1 v (weighted xs F) = weighted xs (fun x => update 1 v (F x)) := by
  funext w
  induction xs with
  | nil => simp [weighted, update]
  | cons x xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons, update] at *
    split
    · next h =>
      simp only [ite_eq_left h, Int.mul_add, Int.mul_left_comm x.2 v.sign] at *
      omega
    · next h =>
      simp only [ite_eq_right h, Int.add_zero] at *

private theorem scan_weighted (A : List (Column m)) (xs : List (Key m × Int))
    (F : Key m → Table m) :
    scan 1 A (weighted xs F) = weighted xs (fun x => scan 1 A (F x)) := by
  induction A with
  | nil => rfl
  | cons v vs ih =>
    change update 1 v (scan 1 vs (weighted xs F)) = _
    rw [ih, update_weighted]
    rfl

private theorem scan_congr {cap : Vec m} {W V : Table m}
    (h : ∀ w, Inside cap w → W w = V w) (A : List (Column m)) :
    ∀ w, Inside cap w → scan 1 A W w = scan 1 A V w := by
  induction A with
  | nil => exact h
  | cons v vs ih =>
    intro w hw
    change update 1 v (scan 1 vs W) w = update 1 v (scan 1 vs V) w
    rw [update, update, ih w hw]
    split
    · rw [ih _ (fun i => Nat.le_trans (Nat.sub_le _ _) (hw i))]
    · rfl

/-- Reference computation on the half-open digit interval [j,j+t). -/
def run (A : List (Column m)) (b : Vec m) (j : Nat) : Nat → Table m → Table m
  | 0, W => W
  | t+1, W => fun w => scan 1 (active A (j+t)) (run A b j t W) (pick b (j+t) w)

theorem run_add (A : List (Column m)) (b : Vec m) (j s t : Nat) (W : Table m) :
    run A b j (s+t) W = run A b (j+s) t (run A b j s W) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ, run, ih, run, Nat.add_assoc]

theorem run_zero (A : List (Column m)) (b : Vec m) (t : Nat) :
    run A b 0 t start = table A b t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, Nat.zero_add, ih, table]

theorem run_weighted (A : List (Column m)) (b : Vec m) (j t : Nat)
    (xs : List (Key m × Int)) (F : Key m → Table m) :
    run A b j t (weighted xs F) = weighted xs (fun x => run A b j t (F x)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext w
    rw [run, ih, scan_weighted]
    rfl

theorem run_congr (A : List (Column m)) (b : Vec m) (j t : Nat) {W V : Table m}
    (h : ∀ w, Inside (residual b j) w → W w = V w) :
    ∀ w, Inside (residual b (j+t)) w → run A b j t W w = run A b j t V w := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro w hw
    rw [run,run]
    exact scan_congr ih _ _ (pick_inside hw)

/-- A specified column exists, even if all its entries cancel. -/
def Represents (A : List (Column m)) (b : Vec m) (j t : Nat) (M : Matrix m) (x : Key m) :=
  ∃ T, M[x]? = some T ∧ Agrees (residual b (j+t)) T (run A b j t (basis x))

theorem action_agrees {A : List (Column m)} {b : Vec m} {j t : Nat}
    {T : States m} {W : Table m} {N : Matrix m}
    (hc : Agrees (residual b j) T W)
    (hn : ∀ p ∈ T.toList, Represents A b j t N p.1) :
    Agrees (residual b (j+t)) (action N T) (run A b j t W) := by
  intro w hw
  have h : run A b j t (weighted T.toList basis) w = run A b j t W w := by
    rw [weighted_basis]
    exact run_congr A b j t hc w hw
  rw [action_value, ← h, run_weighted]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨S,he,hs⟩ := hn p hp
  dsimp only [column]
  rw [HashMap.getD_eq_getD_getElem?, he, Option.getD_some, hs _ hw]

theorem compose_represents {A : List (Column m)} {b : Vec m} {j s t : Nat}
    {M N : Matrix m} {x : Key m} (hm : Represents A b j s M x)
    (hn : ∀ y ∈ outputs M, Represents A b (j+s) t N y) :
    Represents A b j (s+t) (compose M N) x := by
  obtain ⟨T,ht,hc⟩ := hm
  refine ⟨_,compose_get ht N,?_⟩
  rw [run_add, ← Nat.add_assoc]
  exact action_agrees hc (fun _ hp => hn _ (output_mem ht hp))

end HookLean.Sparse

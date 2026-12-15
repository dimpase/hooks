import HookLean.SystemArithmetic

/-!
# One forward pass for an increasing list of requests

A request is either an address or a request for a zero word. The
latter never moves the input head. For actual addresses one head
consumes the source from left to right, with a single binary counter.
Each iteration advances the source head or discharges a request.
-/

namespace HookLean.BitModel.Index.Forward

variable {Q u j W s n : Nat} {α : Type}

/-- All actual addresses are in the half-open interval [u,Q)
and occur in strictly increasing order. -/
def Ordered (Q u : Nat) : List (Option Nat) → Prop
  | [] => True
  | none::rs => Ordered Q u rs
  | some j::rs => u ≤ j ∧ j < Q ∧ Ordered Q (j+1) rs

theorem ordered_ofFn (f : Fin n → Option Nat)
    (hb : ∀ i a, f i = some a → u ≤ a ∧ a < Q)
    (ho : ∀ i j a b, i < j → f i = some a → f j = some b → a < b) :
    Ordered Q u (List.ofFn f) := by
  induction n generalizing u with
  | zero => simp [Ordered]
  | succ n ih =>
    rw [List.ofFn_succ]
    have h (i j : Fin n) (a b : Nat) (hij : i < j) :=
      ho i.succ j.succ a b (Nat.succ_lt_succ hij)
    cases h₀ : f 0 with
    | none => exact ih (fun i => f i.succ) (fun i => hb i.succ) h
    | some j =>
      have hj := hb 0 _ h₀
      exact ⟨hj.1,hj.2,ih (fun i => f i.succ) (fun i a ha =>
        ⟨ho 0 i.succ j a (Nat.succ_pos _) h₀ ha, (hb i.succ _ ha).2⟩) h⟩

/-- Reference result for one request, including missing entries. -/
def atRequest (d : α) (xs : List α) : Option Nat → α
  | none => d
  | some j => xs[j]?.getD d

/-- A visit allows for a comparison and a counter advance, moving a
record, copying a selected word, a return pass and control. -/
def visit (W s : Nat) := 22*W + 4*s + 16

/-- The iteration limit serves as a structural recursion parameter.
The bound below shows that no outstanding request ever reaches zero
fuel on ordered inputs. The only data-dependent choice in the scan
of actual addresses is the comparison by the borrow bit. -/
def go (W s : Nat) (d : α) : Nat → Nat → List α → List (Option Nat) → List α × Nat
  | 0, _, _, _ => ([],0)
  | _+1, _, _, [] => ([],0)
  | t+1, u, xs, none::rs =>
    let v := go W s d t u xs rs
    (d::v.1, v.2 + 2*s + 4)
  | t+1, u, xs, some j::rs =>
    let c := minus W u j false
    let p := plus W u 0 true
    let v := go W s d t p.1 xs.tail (if c.1.2 then some j::rs else rs)
    (if c.1.2 then v.1 else xs.headD d :: v.1, v.2 + c.2 + p.2 + 4*s + 14)

theorem go_cost (W s : Nat) (d : α) (t u : Nat) (xs : List α) (rs : List (Option Nat)) :
    (go W s d t u xs rs).2 ≤ t * visit W s := by
  induction t generalizing u xs rs with
  | zero => simp [go]
  | succ t ih =>
    rw [Nat.succ_mul]
    cases rs with
    | nil => simp [go]
    | cons r rs =>
      cases r with
      | none =>
        have h := ih u xs rs
        simp only [go]
        unfold visit at *
        omega
      | some j =>
        have h := ih (plus W u 0 true).1 xs.tail
          (if (minus W u j false).1.2 then some j::rs else rs)
        simp only [go, minus_cost, plus_cost]
        unfold visit at *
        omega

theorem go_eq (s : Nat) (d : α) (xs : List α) (rs : List (Option Nat))
    (hQ : Q ≤ 2^W) (hu : u ≤ Q) (ho : Ordered Q u rs)
    (t : Nat) (ht : Q-u+rs.length ≤ t) :
    (go W s d t u (xs.drop u) rs).1 = rs.map (atRequest d xs) := by
  induction t generalizing u rs with
  | zero =>
    have hr : rs.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hr]
    rfl
  | succ t ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [List.length_cons] at ht
      cases r with
      | none =>
        rw [go, List.map_cons]
        exact congrArg (List.cons d) (ih rs hu ho (by omega))
      | some j =>
        obtain ⟨hle,hj,hr⟩ := ho
        have hj' := Nat.lt_of_lt_of_le hj hQ
        have hu' := Nat.lt_of_le_of_lt hle hj'
        simp only [go, (minus_result hu' hj').1, plus_eq hu' (Nat.two_pow_pos W) true,
          Bool.toNat_true, Nat.add_zero, List.tail_drop]
        by_cases h : u < j
        · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left rfl]
          exact ih (some j::rs) (by omega) ⟨h,hj,hr⟩ (by rw [List.length_cons]; omega)
        · have he : u = j := by omega
          subst j
          simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.map_cons, atRequest,
            List.headD_eq_head?_getD, List.head?_drop]
          rw [ih rs hj hr (by omega)]

def readMany (W s Q : Nat) (d : α) (xs : List α) (rs : List (Option Nat)) :=
  go W s d (Q+rs.length) 0 xs rs

theorem readMany_spec (s : Nat) (d : α) (xs : List α) (rs : List (Option Nat))
    (hQ : Q ≤ 2^W) (ho : Ordered Q 0 rs) :
    (readMany W s Q d xs rs).1 = rs.map (atRequest d xs) ∧
    (readMany W s Q d xs rs).2 ≤ (Q+rs.length)*visit W s := by
  refine ⟨?_,go_cost ..⟩
  simpa only [readMany, List.drop_zero] using
    go_eq s d xs rs hQ (Nat.zero_le _) ho (Q+rs.length) (by simp)

example : (readMany 3 7 6 0 [1,2,3,4,5,6] [none,some 0,some 2,none,some 5]).1 =
    [0,1,3,0,6] := by decide +kernel

end HookLean.BitModel.Index.Forward

import HookLean.Forward
import HookLean.DenseBounds

/-!
# Lexicographic order of the three carry-table traversals

Coordinates are stored least significant first. A change of radix or
insertion of fixed parity bits preserves address order. Subtracting a
column under its guard changes the address by a fixed amount.
-/

namespace HookLean.BitModel.Index.Forward
open Carry Dense

variable {D E m Q : Nat}

theorem compare_digits {a b x y : Nat} (hx : x < D) (hy : y < D) :
    x + D*a < y + D*b ↔ a < b ∨ (a = b ∧ x < y) := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact Or.inl hab
    by_cases he : a = b
    · subst b; exact Or.inr ⟨rfl,by omega⟩
    have hh := Nat.mul_le_mul_left D (show b+1 ≤ a by omega)
    rw [Nat.mul_succ] at hh
    omega
  · rintro (h|⟨rfl,h⟩)
    · have hh := Nat.mul_le_mul_left D h
      rw [Nat.mul_succ] at hh
      omega
    · omega

theorem address_inj (hd : 0 < D) {x y : Vec m} (hx : ∀ i, x i < D) (hy : ∀ i, y i < D)
    (h : address D x = address D y) : x = y := by
  obtain ⟨i,rfl⟩ := Products.box_cover D m hd x hx
  obtain ⟨j,rfl⟩ := Products.box_cover D m hd y hy
  rw [address_box D hd, address_box D hd] at h
  exact congrArg _ (Fin.ext h)

/-- Coordinate maps need preserve order only on the digits being compared. -/
theorem rebase (hd : 0 < D) (x y : Vec m) (F : Fin m → Nat → Nat)
    (hx : ∀ i, x i < D) (hy : ∀ i, y i < D)
    (hu : ∀ i, F i (x i) < E) (hv : ∀ i, F i (y i) < E)
    (hf : ∀ i, x i < y i → F i (x i) < F i (y i))
    (h : address D x < address D y) :
    address E (fun i => F i (x i)) < address E (fun i => F i (y i)) := by
  induction m with
  | zero => simp [address] at h
  | succ m ih =>
    rw [address, address, compare_digits (hx 0) (hy 0)] at h
    rw [address, address, compare_digits (hu 0) (hv 0)]
    rcases h with h|⟨h,h₀⟩
    · exact Or.inl (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => F i.succ)
        (fun i => hx _) (fun i => hy _) (fun i => hu _) (fun i => hv _) (fun i => hf _) h)
    · have he := address_inj hd (fun i => hx i.succ) (fun i => hy i.succ) h
      refine Or.inr ⟨?_,hf 0 h₀⟩
      exact congrArg (address E) (funext fun i => congrArg (F i.succ) (congrFun he i))

theorem address_sub (D : Nat) (v w : Vec m) (h : ∀ i, v i ≤ w i) :
    address D (fun i => w i - v i) + address D v = address D w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ht := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => h _)
    rw [address, address, address, ← ht, Nat.mul_add]
    have := h 0
    omega

/-- A request function for the box of radix `D` reading a source of
length `Q`. Skipped positions have no address and impose no constraint. -/
structure Increasing (D Q : Nat) (f : Vec m → Option Nat) : Prop where
  bound : ∀ x, (∀ i, x i < D) → ∀ a, f x = some a → a < Q
  strict : ∀ x y, (∀ i, x i < D) → (∀ i, y i < D) → address D x < address D y →
    ∀ a b, f x = some a → f y = some b → a < b

theorem Increasing.ordered {f : Vec m → Option Nat} (h : Increasing D Q f) (hd : 0 < D) :
    Ordered Q 0 (List.ofFn fun i => f (Products.box D m i)) := by
  apply ordered_ofFn
  · exact fun i a he => ⟨Nat.zero_le _, h.bound _ (box_lt _ hd i) a he⟩
  · exact fun i j a b hij => h.strict _ _ (box_lt _ hd i) (box_lt _ hd j)
      (by rw [address_box D hd, address_box D hd]; exact hij) a b

def pad (D : Nat) (w : Vec m) : Option Nat :=
  if ∀ i, w i < D then some (address D w) else none

def shifted (D : Nat) (v w : Vec m) : Option Nat :=
  if ∀ i, v i ≤ w i then some (address D (fun i => w i - v i)) else none

def parity (D : Nat) (b c : Vec m) : Option Nat :=
  some (address (2*D) (pick b 0 c))

theorem pad_order (he : 0 < E) (hd : 0 < D) : Increasing E (D^m) (pad (m := m) D) where
  bound x _ a ha := by
    unfold pad at ha
    split at ha
    next h => cases ha; exact address_lt D hd x h
    next => contradiction
  strict x y hx hy h a b ha hb := by
    unfold pad at ha hb
    split at ha <;> try contradiction
    next hu =>
      split at hb <;> try contradiction
      next hv =>
        cases ha; cases hb
        exact rebase he x y (fun _ z => z) hx hy hu hv (fun _ h => h) h

theorem shifted_order (hd : 0 < D) (v : Vec m) : Increasing D (D^m) (shifted D v) where
  bound x hx a ha := by
    unfold shifted at ha
    split at ha
    · cases ha; exact address_lt D hd _ fun i => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hx i)
    · contradiction
  strict x y _ _ h a b ha hb := by
    unfold shifted at ha hb
    split at ha <;> try contradiction
    next hx =>
      split at hb <;> try contradiction
      next hy =>
        cases ha; cases hb
        rw [← address_sub D v x hx, ← address_sub D v y hy] at h
        omega

theorem parity_order (hd : 0 < D) (b : Vec m) : Increasing D ((2*D)^m) (parity D b) where
  bound x hx a ha := by
    cases ha
    exact address_lt _ (by omega) _ (pick_lt D b 0 x hx)
  strict x y hx hy h a c ha hc := by
    cases ha; cases hc
    exact rebase hd x y (fun i t => digit (b i) 0 + 2*t) hx hy
      (pick_lt D b 0 x hx) (pick_lt D b 0 y hy) (fun _ h => by omega) h

end HookLean.BitModel.Index.Forward

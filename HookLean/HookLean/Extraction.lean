import HookLean.Factorial
import HookLean.Grid

/-!
# Coefficient extraction on a weighted lower set

The key fact is that two different vectors of the same positive weight cannot
dominate one another coordinate by coordinate. No polynomial library is needed.
The list of exponent vectors is finite and has no repeated elements.
-/

namespace HookLean

abbrev Point := List Nat
abbrev Values := Point → Int

/-- Product of powers. The theorems below require compatible dimensions. -/
def monomial : Point → Values
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: bs, x :: xs => (x : Int)^b * monomial bs xs

/-- Apply the forward differences given by a multi-index at the origin. -/
def mixed : Point → Values → Int
  | [], F => F []
  | a :: as, F => diff a (fun t => mixed as (fun xs => F (t :: xs))) 0

theorem mixed_add (a : Point) (F G : Values) :
    mixed a (fun x => F x + G x) = mixed a F + mixed a G := by
  induction a generalizing F G with
  | nil => rfl
  | cons a as ih => simp only [mixed, ih, diff_add]

theorem mixed_mul (a : Point) (c : Int) (F : Values) :
    mixed a (fun x => c * F x) = c * mixed a F := by
  induction a generalizing F with
  | nil => rfl
  | cons a as ih => simp only [mixed, ih, diff_const_mul]

@[simp] theorem mixed_zero (a : Point) : mixed a (fun _ => 0) = 0 := by
  simpa using mixed_mul a 0 (fun _ => 1)

theorem mixed_monomial_cons (a b : Nat) (as bs : Point) :
    mixed (a :: as) (monomial (b :: bs)) =
    diff a (fun t => (t : Int)^b) 0 * mixed as (monomial bs) := by
  simp only [mixed, monomial, mixed_mul, diff_mul_const]

/-- Weighted triangularity, including all lower weights. -/
theorem mixed_monomial {ws a b : Point} (hp : ∀ w ∈ ws, 0 < w)
    (ha : a.length = ws.length) (hb : b.length = ws.length)
    (hw : wt ws b ≤ wt ws a) :
    mixed a (monomial b) = if a = b then (multiFact a : Int) else 0 := by
  induction ws generalizing a b with
  | nil =>
    simp at ha hb
    subst a b
    simp [mixed, monomial, multiFact]
  | cons w ws ih =>
    cases a with
    | nil => simp at ha
    | cons a as =>
      cases b with
      | nil => simp at hb
      | cons b bs =>
        have hpos : 0 < w := hp w (by simp)
        have hps : ∀ v ∈ ws, 0 < v := fun v hv => hp v (by simp [hv])
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp only [wt] at hw
        rw [mixed_monomial_cons]
        by_cases h : a = b
        · subst b
          rw [diff_pow_self, ih hps ha hb (by omega)]
          by_cases hs : as = bs <;> simp [hs, multiFact]
        · by_cases hba : b < a
          · simp [diff_pow_lt hba, h]
          · have hl := Nat.mul_lt_mul_of_pos_left (show a < b by omega) hpos
            have hlt : wt ws bs < wt ws as := by omega
            have hs : as ≠ bs := by intro eq; subst bs; omega
            rw [ih hps ha hb (Nat.le_of_lt hlt)]
            simp [h, hs]

/-- If the samples have magnitude at most B, the difference adds at
most the sum of the orders to the binary length. -/
theorem mixed_bound {ws a : Point} (ha : a.length = ws.length) (F : Values) (B : Nat)
    (h : ∀ x : Point, x.length = ws.length → wt ws x ≤ wt ws a → (F x).natAbs ≤ B) :
    (mixed a F).natAbs ≤ 2^a.sum * B := by
  induction ws generalizing a F with
  | nil =>
    simp at ha
    subst a
    simpa [mixed] using h [] rfl (Nat.le_refl _)
  | cons w ws ih =>
    cases a with
    | nil => simp at ha
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at ha
      rw [mixed, List.sum_cons, Nat.pow_add, Nat.mul_assoc]
      apply diff_abs_bound
      intro t _ ht
      apply ih ha
      intro x hx hle
      apply h (t :: x) (by simp [hx])
      exact Nat.add_le_add (Nat.mul_le_mul_left w (by omega)) hle

/-- Sparse polynomial evaluated with integral coefficients. -/
def expansion (support : List Point) (c : Values) (x : Point) : Int :=
  (support.map fun a => c a * monomial a x).sum

theorem extract {ws a : Point} {support : List Point} (hp : ∀ w ∈ ws, 0 < w)
    (ha : a.length = ws.length) (hd : support.Nodup)
    (hb : ∀ b ∈ support, b.length = ws.length ∧ wt ws b ≤ wt ws a)
    (c : Values) :
    mixed a (expansion support c) =
      if a ∈ support then c a * (multiFact a : Int) else 0 := by
  induction support with
  | nil => simp [show expansion [] c = fun _ => 0 by funext; simp [expansion]]
  | cons b bs ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hd
    obtain ⟨hlen, hwt⟩ := hb b (by simp)
    have he : expansion (b :: bs) c =
        fun x => c b * monomial b x + expansion bs c x := by
      funext x; simp [expansion]
    rw [he, mixed_add, mixed_mul, mixed_monomial hp ha hlen hwt,
      ih hnd (fun t ht => hb t (by simp [ht]))]
    by_cases heq : a = b
    · subst b; simp [hnot]
    · simp [heq]

/-- Scaled Frobenius characteristic at pᵢ = i·xᵢ. The scaling by n!
allows all computations to take place over the integers. -/
def scaled (n : Nat) (X : Values) : Values :=
  expansion (Grid.layer n n) (fun a => ((fact n / multiFact a : Nat) : Int) * X a)

/-- Recover any entry of an arbitrary integer class function. -/
theorem extract_scaled {n : Nat} (X : Values) {a : Point} (ha : a ∈ Grid.layer n n) :
    mixed a (scaled n X) = (fact n : Int) * X a := by
  obtain ⟨hlen, hwt, _⟩ := Grid.mem_layer.mp ha
  have hlen' : a.length = (weights n).length := by simp [hlen]
  have hd := multiFact_dvd (weights_pos n) hlen'
  rw [hwt] at hd
  have low : ∀ b ∈ Grid.layer n n,
      b.length = (weights n).length ∧ wt (weights n) b ≤ wt (weights n) a := by
    intro b hb
    obtain ⟨l, w, _⟩ := Grid.mem_layer.mp hb
    simp [l, w, hwt]
  unfold scaled
  rw [extract (weights_pos n) hlen' (Grid.nodup_layer n n) low, ite_eq_left ha,
    Int.mul_right_comm, ← Int.natCast_mul, Nat.div_mul_cancel hd]

end HookLean

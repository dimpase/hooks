import HookMathlib.SquareQuartic
import HookMathlib.QuasiDefs
import Mathlib.Algebra.Polynomial.Roots

/-!
# The four residue classes of the double-hook bound

The quartic in Section 1.3 is polynomial on each class modulo four
from the outset. Even if an arbitrary initial segment is discarded,
every valid quasiperiod is divisible by four.
-/

noncomputable section
namespace HookLean.Extremal
open Polynomial

def piece (r : ℕ) : ℚ[X] :=
  C (1/6 : ℚ) * (X^4 + 2*X^3 - 4*X^2 + 19*X + C (correction r : ℚ))

theorem eval_piece (r : ℕ) (x : ℚ) :
    (piece r).eval x = (x^4 + 2*x^3 - 4*x^2 + 19*x + correction r) / 6 := by
  simp [piece]
  ring

theorem correction_mod (j : ℕ) : correction (j%4) = correction j := by
  have h : (j*(j+1))%4 = (j%4*(j%4+1))%4 := by
    rw [Nat.mul_mod j,Nat.mul_mod (j%4) (j%4+1),Nat.mod_mod,Nat.mod_add_mod]
  unfold correction
  split <;> split <;> omega

theorem Q_piece (j : ℕ) : (Q j : ℚ) = (piece (j%4)).eval (j : ℚ) := by
  rw [eval_piece, correction_mod]
  have h := congrArg (Int.cast : ℤ → ℚ) (Young.Square.zeroSix_eq j)
  unfold Young.Square.zeroSix at h
  push_cast at h
  linarith

theorem Q_initial : (List.range 6).map Q = [1,3,9,27,67,145] := by decide

theorem Q_quasipolynomial : Growth.EventuallyQP (fun j => (Q j : ℤ)) := by
  exact ⟨0,4,by decide,piece,fun j _ => by rw [Int.cast_natCast, Q_piece]⟩

/-- On this progression the residue modulo p is zero and the residue
modulo four is the fixed class of m. Agreement at infinitely many
arguments forces the two rational polynomials to be equal. -/
private theorem common_piece {p T : ℕ} (hp : 0 < p) (P : ℕ → ℚ[X])
    (h : ∀ j ≥ T, (Q j : ℚ) = (P (j%p)).eval (j : ℚ))
    (m : ℕ) (hm : p ∣ m) : P 0 = piece (m%4) := by
  let f : ℕ → ℕ := fun i => m + 4*p*(T+i)
  have hf : Function.Injective (fun i => (f i : ℚ)) := by
    intro i j e
    have ha := Nat.cast_injective (R := ℚ) e
    dsimp only [f] at ha
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4*p)
      (Nat.add_left_cancel ha))
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨i,rfl⟩
  have hi : T ≤ f i := by
    have ht : T+i ≤ 4*p*(T+i) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold f
    omega
  have h₁ : f i % p = 0 := Nat.mod_eq_zero_of_dvd
    (dvd_add hm (dvd_mul_of_dvd_left (dvd_mul_left p 4) _))
  have h₂ : f i % 4 = m % 4 := by
    rw [show f i = m + 4*(p*(T+i)) by simp [f,mul_assoc], Nat.add_mul_mod_self_left]
  have he := (h (f i) hi).symm.trans (Q_piece (f i))
  rw [h₁,h₂] at he
  exact he

/-- Four is the least positive quasiperiod, even on the eventual tail. -/
theorem Q_quasiperiod_iff (p : ℕ) (hp : 0 < p) :
    (∃ T : ℕ, ∃ P : ℕ → ℚ[X], ∀ j ≥ T, (Q j : ℚ) = (P (j%p)).eval (j : ℚ)) ↔ 4 ∣ p := by
  constructor
  · rintro ⟨T,P,h⟩
    have hc (m : ℕ) (hm : p ∣ m) : correction (m%4) = 6 := by
      have he := (common_piece hp P h 0 (dvd_zero p)).symm.trans (common_piece hp P h m hm)
      have hx := congrArg (Polynomial.eval (0 : ℚ)) he
      rw [eval_piece,eval_piece,show correction (0%4) = 6 by decide] at hx
      exact_mod_cast (show (correction (m%4) : ℚ) = 6 by linarith)
    have ha := hc p (dvd_refl p)
    have hb := hc (2*p) (dvd_mul_left p 2)
    apply Nat.dvd_of_mod_eq_zero
    have he : 2*p%4 = 2*(p%4)%4 := by omega
    rw [he] at hb
    have hr : p%4 = 0 ∨ p%4 = 1 ∨ p%4 = 2 ∨ p%4 = 3 := by omega
    rcases hr with e | e | e | e
    · exact e
    · rw [e] at ha
      exact absurd ha (by decide)
    · rw [e] at ha
      exact absurd ha (by decide)
    · rw [e] at hb
      exact absurd hb (by decide)
  · intro hd
    exact ⟨0,fun i => piece (i%4),fun j _ => by simp only [Nat.mod_mod_of_dvd j hd, Q_piece]⟩

end HookLean.Extremal

import HookMathlib.WedgeBlocks

/-!
# The trivial and sign lines in the graded exterior representation

Specialize the independent-block formula to a single block. At size one
the two characters agree and give the same polynomial.
-/

noncomputable section
namespace HookLean.Young
open Polynomial Equiv TauCeti Representation ClassFunction

variable {m : ℕ}

private theorem singleBlock (s : Bool) (ρ : Representation ℂ (Perm (Fin m)) ℂ)
    (h : ofCharacter ρ = youngClass m (fun _ : Unit => s) (fun _ => m)) :
    Hooks.series (m+1) (fun j => (Module.finrank ℂ
      (IntertwiningMap ρ ((permRep m).exteriorPower j)) : ℤ)) = wedgeFactor s m := by
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := Perm (Fin m))).ne')
  let f := coloringOfSum (fun _ : Unit => m) (show ∑ _ : Unit, m = m by simp)
  have he (j : ℕ) :
      Module.finrank ℂ (IntertwiningMap ρ ((permRep m).exteriorPower j)) =
      Module.finrank ℂ (IntertwiningMap ((permRep m).exteriorPower j)
        (signedYoung ℂ (fun _ => s) f).ρ) := by
    apply Nat.cast_injective (R := ℂ)
    rw [← characterPairing_ofCharacter_eq_finrank, ← characterPairing_ofCharacter_eq_finrank,
      h, signedYoung_class, characterPairing_symm]
  simp_rw [he, permWedge_signed_series, Fintype.prod_unique]

theorem permWedge_trivial_series (hm : 0 < m) :
    Hooks.series (m+1) (fun j => (Module.finrank ℂ
      (IntertwiningMap (trivial ℂ (Perm (Fin m)) ℂ) ((permRep m).exteriorPower j)) : ℤ)) =
      1 + X := by
  have he : wedgeFactor false m = 1 + X := by simp [wedgeFactor, hm.ne']
  rw [← he]
  apply singleBlock
  apply ch_injective
  rw [ch_young _ _ (by simp), Fintype.prod_unique, ch_apply, stableFrobeniusCharacteristic_trivial]
  rfl

theorem permWedge_sign_series (hm : 0 < m) :
    Hooks.series (m+1) (fun j => (Module.finrank ℂ
      (IntertwiningMap (Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin m)))
        ((permRep m).exteriorPower j)) : ℤ)) = X ^ (m-1) * (1 + X) := by
  have he : wedgeFactor true m = X ^ (m-1) * (1 + X) := by simp [wedgeFactor, hm.ne']
  rw [← he]
  apply singleBlock
  apply ch_injective
  rw [ch_young _ _ (by simp), Fintype.prod_unique, ch_apply, stableFrobeniusCharacteristic_sign]
  rfl

end HookLean.Young

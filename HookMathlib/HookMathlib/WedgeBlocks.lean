import HookMathlib.WedgeHom

/-!
# One wedge factor for each independent block

A signed Young block of size m can meet the marked subset in m-1 or m
points. An unsigned block can meet it in zero or one. Empty blocks
have one choice. The sum over degrees therefore factors locally.
-/

noncomputable section
namespace HookLean.Young
open Equiv Polynomial

def wedgeFactor (s : Bool) (m : ℕ) : ℤ[X] :=
  if m = 0 then 1 else if s then X ^ (m-1) * (1 + X) else 1 + X

namespace Wedge

abbrev Slot (s : Bool) (m : ℕ) :=
  {k : Fin (m+1) // (s = true → m - k.val ≤ 1) ∧ (s = false → k.val ≤ 1)}

theorem factor_sum (s : Bool) (m : ℕ) :
    wedgeFactor s m = ∑ k : Slot s m, (X : ℤ[X]) ^ k.val.val := by
  cases m with
  | zero =>
    let z : Slot s 0 := ⟨0, by simp⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)
      (fun a _ ha => (ha (Subtype.ext (Fin.ext (by omega)))).elim)]
    simp [wedgeFactor, z]
  | succ m =>
    let x := if s then m else 0
    have hx : x ≤ m := by unfold x; split <;> omega
    let a : Slot s (m+1) := ⟨⟨x, by omega⟩, by cases s <;> simp [x]⟩
    let b : Slot s (m+1) := ⟨⟨x+1, by omega⟩, by cases s <;> simp [x]⟩
    rw [Fintype.sum_eq_add a b]
    · cases s <;> simp [wedgeFactor, a, b, x, mul_add, pow_succ]
    · simp [a,b]
    · rintro ⟨⟨k,hk⟩,hc⟩ hn
      exfalso
      cases s <;> simp [a,b,x] at hc hn <;> omega

variable {I : Type} [Fintype I] {n : ℕ} (s : I → Bool) (r : I → ℕ)

abbrev Slots := (i : I) → Slot (s i) (r i)
abbrev Tables (n : ℕ) :=
  Σ j : Fin (n+1), Table s id r (Hooks.sliceSizes n j.val) Finset.univ

def degree (y : Slots s r) := ∑ i, (y i).val.val

def layers (y : Slots s r) (p : I × Bool) :=
  if p.2 then (y p.1).val.val else r p.1 - (y p.1).val.val

variable {s r}

omit [Fintype I] in
theorem rows (y : Slots s r) (i : I) : rowSum (layers s r y) i = r i := by
  have h := (y i).val.isLt
  simp [rowSum, layers]
  omega

def build (hr : ∑ i, r i = n) (y : Slots s r) : Tables s r n := by
  have hd : degree s r y ≤ n := by
    rw [← hr]
    exact Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (y i).val.isLt
  refine ⟨⟨degree s r y,Nat.lt_succ_of_le hd⟩,layers s r y,
    rows y,fun b _ => ?_, fun _ k h => (h (Finset.mem_univ k)).elim,fun i b h => ?_⟩
  · cases b
    · have he := (Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => rows y i)).trans hr
      change ∑ i, ∑ b, layers s r y (i,b) = n at he
      simp only [Fintype.sum_bool, Finset.sum_add_distrib] at he
      change ∑ i, layers s r y (i,false) = n - (∑ i, layers s r y (i,true))
      omega
    · rfl
  · cases b
    · exact (y i).prop.1 (by simpa using h)
    · exact (y i).prop.2 (by simpa using h)

theorem build_injective (hr : ∑ i, r i = n) :
    Function.Injective (build (s := s) hr) := by
  intro a b he
  funext i
  exact Subtype.ext (Fin.ext (congrArg (fun z => z.2.val (i,true)) he))

theorem build_surjective (hr : ∑ i, r i = n) :
    Function.Surjective (build (s := s) hr) := by
  rintro ⟨j,t,ht⟩
  have row (i : I) : t (i,true) + t (i,false) = r i := by
    simpa only [rowSum, Fintype.sum_bool] using ht.rows i
  let a : Slots s r := fun i => ⟨⟨t (i,true),Nat.lt_succ_of_le (ht.le_row i true)⟩,
    fun h => by
      have := ht.cap i false (by simp [h])
      have := row i
      change r i - t (i,true) ≤ 1
      omega,
    fun h => ht.cap i true (by simp [h])⟩
  have he : layers s r a = t := by
    funext ⟨i,b⟩
    cases b
    · change r i - t (i,true) = t (i,false)
      rw [← row i, Nat.add_sub_cancel_left]
    · rfl
  refine ⟨a,?_⟩
  have hd : (build hr a).1 = j := Fin.ext (ht.cols true (Finset.mem_univ _))
  exact Sigma.ext hd ((Subtype.heq_iff_coe_eq (by intro t; rw [hd])).mpr he)

def slotsEquiv (hr : ∑ i, r i = n) : Slots s r ≃ Tables s r n :=
  Equiv.ofBijective (build hr) ⟨build_injective hr,build_surjective hr⟩

theorem tables_series [DecidableEq I] (hr : ∑ i, r i = n) :
    Hooks.series (n+1) (fun j => (Nat.card (Table s id r (Hooks.sliceSizes n j) Finset.univ) : ℤ)) =
      ∏ i, wedgeFactor (s i) (r i) := by
  classical
  let : ∀ j, Fintype (Table s id r (Hooks.sliceSizes n j) Finset.univ) :=
    fun _ => Fintype.ofFinite _
  calc
    _ = ∑ x : Tables s r n, (X : ℤ[X]) ^ x.1.val := by
      rw [Hooks.series, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_eq_natCast, Nat.card_eq_fintype_card]
    _ = ∑ y : Slots s r, (X : ℤ[X]) ^ degree s r y := by
      symm
      exact Fintype.sum_equiv (slotsEquiv hr) _ _ (fun y => rfl)
    _ = _ := by
      simp_rw [factor_sum, Fintype.prod_sum, Finset.prod_pow_eq_pow_sum, degree]

end Wedge

open TauCeti Representation ClassFunction
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r : I → ℕ}

/-- All marked blocks in an induced module contribute independently. -/
theorem permWedge_signed_series (s : I → Bool) (f : Coloring n r) :
    Hooks.series (n+1) (fun j => (Module.finrank ℂ
      (IntertwiningMap ((permRep n).exteriorPower j) (signedYoung ℂ s f).ρ) : ℤ)) =
        ∏ i, wedgeFactor (s i) (r i) := by
  simp_rw [permWedge_table]
  exact Wedge.tables_series (coloring_total f)

theorem permWedge_stabilizer (s : I → Bool) (f : Coloring n r) (j : ℕ) :
    Module.finrank ℂ (IntertwiningMap
      (((permRep n).exteriorPower j).comp (youngSubgroup f.val).subtype)
      (Representation.ofLinearCharacter (youngLine ℂ s f))) =
    Module.finrank ℂ (IntertwiningMap ((permRep n).exteriorPower j) (signedYoung ℂ s f).ρ) := by
  classical
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := Perm (Fin n))).ne')
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := youngSubgroup f.val)).ne')
  apply Nat.cast_injective (R := ℂ)
  rw [← characterPairing_ofCharacter_eq_finrank, ← characterPairing_ofCharacter_eq_finrank]
  exact (characterPairing_indFDRep (by simp [isUnit_iff_ne_zero])
    (FDRep.ofLinearCharacter (youngLine ℂ s f)) (FDRep.of ((permRep n).exteriorPower j))).symm

/-- Contribution of a single intersection matrix before division by 1+X. -/
theorem permWedge_matrix_series {d e : ℕ} {M : Hooks.Table d e} (f : Coloring n M) :
    Hooks.series (n+1) (fun j => (Module.finrank ℂ (IntertwiningMap
      (((permRep n).exteriorPower j).comp (youngSubgroup f.val).subtype)
      (Representation.ofLinearCharacter
        (youngLine ℂ (fun p => Hooks.mark p.1 ^^ Hooks.mark p.2) f))) : ℤ)) =
      X ^ Hooks.w M * (1 + X) ^ Hooks.h M := by
  simp_rw [permWedge_stabilizer, permWedge_signed_series, ← Hooks.product_eq]
  apply Finset.prod_congr rfl
  intro p _
  have he : (Hooks.mark p.1 ^^ Hooks.mark p.2) = true ↔ Hooks.opposite p := by
    rcases Nat.mod_two_eq_zero_or_one p.1.val with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one p.2.val with h' | h' <;>
      simp [Hooks.opposite, Hooks.mark, h, h']
  simp only [wedgeFactor, Hooks.factor, he]

end HookLean.Young

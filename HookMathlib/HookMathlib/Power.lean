module

public import Mathlib.GroupTheory.Perm.Centralizer

public section

/-!
# Conjugacy of generators of a cyclic subgroup of a symmetric group

Raising a permutation to a power coprime to its order preserves each
cycle's support and hence the entire cycle type. This is the group-theoretic
input to the rationality argument for characters.
-/

namespace HookLean.Symmetric

open Equiv Equiv.Perm

/-- Coprime powers preserve cycle type, including when some cycle lengths
are repeated. The splitting into disjoint factors accounts for multiplicity. -/
theorem cycleType_pow_coprime {α : Type*} [Fintype α] [DecidableEq α]
    (g : Perm α) {k : ℕ} (hk : k.Coprime (orderOf g)) :
    (g ^ k).cycleType = g.cycleType := by
  induction g using cycle_induction_on with
  | base_one => rw [one_pow]
  | base_cycles σ hσ =>
    rw [(hσ.pow_iff.mpr hk).cycleType, hσ.cycleType, support_pow_coprime hk]
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    rw [hd.orderOf] at hk
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow k k).cycleType_mul, hd.cycleType_mul,
      ihσ (hk.of_dvd_right (Nat.dvd_lcm_left _ _)),
      ihτ (hk.of_dvd_right (Nat.dvd_lcm_right _ _))]

/-- A power having the same order as the original permutation is conjugate
to it. Membership in the subgroup of integer powers allows negative powers. -/
theorem isConj_generator {n : Nat} {g h : Equiv.Perm (Fin n)}
    (hh : h ∈ Subgroup.zpowers g) (ho : orderOf h = orderOf g) : IsConj g h := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hh)
  rw [orderOf_pow, Nat.div_eq_self] at ho
  have hk : (orderOf g).Coprime k :=
    Nat.coprime_iff_gcd_eq_one.mpr (ho.resolve_left (orderOf_pos g).ne')
  exact isConj_of_cycleType_eq (cycleType_pow_coprime g hk.symm).symm

end HookLean.Symmetric

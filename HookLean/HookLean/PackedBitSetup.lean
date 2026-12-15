import HookLean.PackedBitPlans
import HookLean.System

/-!
# Setup allowance for binary plans

The compiler provides the number of column operations. The target
preparation provides the actual stream charge. In addition to that
charge, reserve nine full word operations per pair for transferring
references during concatenation, constructing rows and placing them in
the outer array. Half of one more word operation covers transposition
for sequential consumption, even for the balanced algorithm. The estimates
fit in the setup allowance of `PlanWork`.
-/

namespace HookLean.Packed.Bits

def setupCharge (s w columns stream : Nat) := (columns + 9*s)*w + (stream + w/2)

theorem prepare_le (L w : Nat) (hp : 0 < L) (hw : 32*L ≤ w) (a b c : Paired.Axis) :
    (prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)).2 + w/2 ≤
      (a.length+b.length+c.length+1)*w := by
  rw [prepare_charge, Nat.add_assoc, Nat.succ_mul (a.length+b.length+c.length) w]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem setupCharge_le (L w : Nat) (hp : 0 < L) (hw : 32*L ≤ w) (a b c : Paired.Axis) :
    setupCharge (a.length+b.length+c.length) w
        (PlanWork.compileColumns a.length b.length c.length).2
        (prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)).2 ≤
      PlanWork.compileCost a.length b.length c.length * w := by
  let s := a.length+b.length+c.length
  have hs : s ≤ s*s := by
    cases s with
    | zero => exact Nat.le_refl _
    | succ s => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hcap : 9*s+(s+1) ≤ 2*s*(2*s+3)+1 := by
    rw [Nat.mul_add (2*s) (2*s) 3, Nat.mul_assoc 2 s (2*s), Nat.mul_left_comm s 2 s]
    omega
  apply Nat.le_trans (Nat.add_le_add_left (prepare_le L w hp hw a b c) _)
  rw [← Nat.add_mul, Nat.add_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (PlanWork.compileCost_le _ _ _)
  rw [Nat.add_assoc _ (2*s*(2*s+3)) 1]
  exact Nat.add_le_add_left hcap _

abbrev planTriples (a b c : Paired.Axis) :=
  Paired.pairs (Paired.plans a) (Paired.pairs (Paired.plans b) (Paired.plans c))

/-- Concrete setup charge for the plan with the specified three axes. -/
def termSetup (L w : Nat) (a b c : Paired.Axis) :=
  setupCharge (a.length+b.length+c.length) w
    (PlanWork.compileColumns a.length b.length c.length).2
    (prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)).2

def tripleSetup (L w : Nat) (s : Dense.PlanTriple) :=
  termSetup L w s.1.2 s.2.1.2 s.2.2.2

theorem triples_setup_le (L w : Nat) (hp : 0 < L) (hw : 32*L ≤ w) (a b c : Paired.Axis) :
    (PlanWork.triples a b c).2 * w +
        ((planTriples a b c).map (tripleSetup L w)).sum ≤
      PlanWork.setup a b c * w := by
  rw [PlanWork.setup, PlanWork.triples_result, Nat.add_mul, Nat.mul_assoc]
  apply Nat.add_le_add_left
  apply Dense.sum_map_le
  intro s hs
  obtain ⟨hx,hyz⟩ := Dense.mem_pairs hs
  obtain ⟨hy,hz⟩ := Dense.mem_pairs hyz
  have h := setupCharge_le L w hp hw s.1.2 s.2.1.2 s.2.2.2
  change tripleSetup L w s ≤ _ at h
  rwa [StateBound.plan_rank hx, StateBound.plan_rank hy, StateBound.plan_rank hz] at h

end HookLean.Packed.Bits

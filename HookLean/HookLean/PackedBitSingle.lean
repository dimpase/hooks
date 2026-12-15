import HookLean.PackedBitSetup
import HookLean.PackedBitTables
import HookLean.TreeWork
import HookLean.DenseWork

/-!
# The direct method on binary Frobenius coordinates

Initialization, scan and setup contributions are all measured on the
same list of binary plans. This avoids a separate unmetered enumeration.
-/

namespace HookLean.Packed.Bits

open Dense TreeWork

variable (p : Prices) (k n w : Nat)

/-- One signed plan with separate evaluation and setup charges. -/
def singleTerm (s : Triple) : (Int × Nat) × Nat :=
  let a := s.1.2
  let b := s.2.1.2
  let c := s.2.2.2
  let columns := PlanWork.compileColumns a.length b.length c.length
  let targets := prepare a b c
  let v := scanValue p (8*k^2) (columns.1.map PlanWork.BinaryColumn.decode)
    targets.1 (bits n)
  let z := withSign (phase (a++b++c)) v.1
  ((withSign (s.1.1 + s.2.1.1 + s.2.2.1) z, v.2 + p.termExtra),
    setupCharge (a.length+b.length+c.length) w columns.2 targets.2)

theorem singleTerm_encode (s : PlanTriple) :
    singleTerm p k n w (encodeTriple (bits n) s) =
      (meterSignedTerm p k n s, tripleSetup (bits n) w s) := by
  unfold singleTerm
  dsimp only [encodeTriple, encodePairPlan, Prod.map, encodePlan]
  rw [encodeAxis_length, encodeAxis_length, encodeAxis_length]
  simp only [tripleSetup, termSetup, PlanWork.compileColumns_result, prepare_eq,
    scanValue_pack, meterSignedTerm, phase_sign (show 0 < bits n from Nat.succ_pos _)]
  rfl

def single (a b c : Axis) : Int × Nat :=
  let ts := triples a b c
  let vs := ts.1.map (singleTerm p k n w)
  ((vs.map (fun x => x.1.1)).sum,
    ts.2*w + (vs.map Prod.snd).sum + (vs.map (fun x => x.1.2)).sum)

theorem single_encode (a b c : Paired.Axis) :
    single p k n w (encodeAxis (bits n) a) (encodeAxis (bits n) b) (encodeAxis (bits n) c) =
      let v := meterSignedFormula p k a b c n
      (v.1, (PlanWork.triples a b c).2*w +
        ((planTriples a b c).map (tripleSetup (bits n) w)).sum + v.2) := by
  simp only [single, triples_eq, Prod.map, id_eq, PlanWork.triples_result,
    List.map_map, Function.comp_def, singleTerm_encode, planTriples, meterSignedFormula, meterMap]

theorem single_refines (a b c : Paired.Axis) (hw : 32*bits n ≤ w) :
    let x := single p k n w (encodeAxis (bits n) a) (encodeAxis (bits n) b) (encodeAxis (bits n) c)
    let y := meterSignedFormula p k a b c n
    x.1 = y.1 ∧ x.2 ≤ PlanWork.setup a b c * w + y.2 := by
  rw [single_encode]
  exact ⟨rfl, Nat.add_le_add_right (triples_setup_le (bits n) w (Nat.succ_pos _) hw a b c) _⟩

end HookLean.Packed.Bits

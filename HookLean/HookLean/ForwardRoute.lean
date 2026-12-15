import HookLean.RadixOrder
import HookLean.SystemSlot

/-!
# Compiling a pass over a box of states

Decode states in address order and emit requests for the old table.
The requests can be merged with a single input stream when they
satisfy `Increasing`. Both the state loop and the merge are charged.
-/

namespace HookLean.BitModel.Index.Forward
open Carry Dense BinaryWord

variable {W s m D I Q N : Nat}

theorem visit_le (W s m I : Nat) : visit W s ≤ piece W s m I := by
  unfold visit piece
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- A request and the cost of producing and staging it. -/
def makeRequest (W s D : Nat) (f : Vec m → Option Nat × Nat) (i : Fin (D^m)) :=
  let w := state W D i
  let j := f w.1
  (j.1, w.2 + transfer W s + j.2)

/-- Generate one request per output position, then read the old table
in order. No request causes a restart of the source. -/
def route (W s D Q : Nat) (f : Vec m → Option Nat × Nat) (T : TableBits) : TableBits × Nat :=
  let req := List.ofFn (makeRequest W s D f)
  let out := readMany W s Q (encode s 0) T.toList (req.map Prod.fst)
  (out.1.toArray, (req.map Prod.snd).sum + out.2)

theorem atRequest_pack (s : Nat) (T : Array Int) (j : Option Nat) :
    atRequest (encode s 0) (pack s T).toList j = encode s (atRequest 0 T.toList j) := by
  cases j <;> simp only [atRequest, Array.getElem?_toList, pack, Array.getElem?_map, Option.getD_map]

/-- A request generator is checked only on states inside its box. -/
def Generates (W s I D : Nat) (f : Vec m → Option Nat × Nat) (g : Vec m → Option Nat) :=
  ∀ w, (∀ i, w i < D) → (f w).1 = g w ∧ (f w).2 ≤ 2*piece W s m I

theorem request_spec (hd : Space W D m)
    {f : Vec m → Option Nat × Nat} {g : Vec m → Option Nat}
    (hf : Generates W s I D f g) (i : Fin (D^m)) :
    (makeRequest W s D f i).1 = g (Products.box D m i) ∧
    (makeRequest W s D f i).2 ≤ 4*piece W s m I := by
  have hw := hf _ (box_lt D hd.pos i)
  have u := Nat.le_refl (piece W s m I)
  have hc := state_le u i
  have ht := transfer_le u
  simp only [makeRequest, state_result hd.pos hd.digit hd.box]
  exact ⟨hw.1, by omega⟩

/-- Six elementary budgets per position in the larger of the two
boxes cover all generation, copying, merging and output. -/
theorem route_spec (hd : Space W D m) (hQ : Q ≤ 2^W) (h₁ : D^m ≤ N) (h₂ : Q ≤ N)
    {f : Vec m → Option Nat × Nat} {g : Vec m → Option Nat}
    (hf : Generates W s I D f g) (hg : Increasing D Q g)
    (T : Array Int) (F : Vec m → Int)
    (hF : ∀ w, (∀ i, w i < D) → atRequest 0 T.toList (g w) = F w) :
    Refines (pack s) (route W s D Q f (pack s T))
      (Dense.store D F, N*(6*piece W s m I)) := by
  let req := List.ofFn (makeRequest W s D f)
  have he : req.map Prod.fst = List.ofFn (fun i => g (Products.box D m i)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (request_spec hd hf i).1)
  have hc : (req.map Prod.snd).sum ≤ req.length * (4*piece W s m I) := by
    apply sum_map_le
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (request_spec hd hf i).2
  obtain ⟨hv,hp⟩ := readMany_spec s (encode s 0) (pack s T).toList (req.map Prod.fst) hQ
    (he.symm ▸ hg.ordered hd.pos)
  constructor
  · dsimp only [route]
    rw [hv, he, List.map_ofFn, List.toArray_ofFn]
    conv => rhs; rw [pack, Dense.store, Array.map_ofFn]
    apply congrArg Array.ofFn
    funext i
    simp only [Function.comp_def, atRequest_pack, hF _ (box_lt D hd.pos i)]
  · have hl : req.length = D^m := List.length_ofFn
    rw [List.length_map, hl] at hp
    rw [hl] at hc
    have hl' := Nat.mul_le_mul (show Q+D^m ≤ 2*N by omega) (visit_le W s m I)
    have h₃ := Nat.mul_le_mul_right (4*piece W s m I) h₁
    apply Nat.le_trans (Nat.add_le_add hc hp)
    apply Nat.le_trans (Nat.add_le_add h₃ hl')
    rw [Nat.mul_assoc, Nat.mul_left_comm N 4, Nat.mul_left_comm N 6]
    omega

end HookLean.BitModel.Index.Forward

import HookLean.Carry

/-!
# Cancellation before any higher digits are read

For x+y=b, with y signed and restricted to one bit, the first scan
has support at 0 and 2 only. Thus the entire table already vanishes
after the first parity test whenever b is odd.
-/

namespace HookLean.Carry

private theorem all_one {p : Fin 1 → Prop} : (∀ i, p i) ↔ p 0 :=
  ⟨fun h => h 0,fun h i => by
    have hi : i = (0 : Fin 1) := by omega
    exact hi.symm ▸ h⟩

theorem toy_scan (w : Vec 1) :
    scan 1 toy start w = if w 0 = 0 then 1 else if w 0 = 2 then -1 else 0 := by
  simp only [toy, scan, List.foldr, update, start, all_one, Column.sign, Nat.one_mul]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul]
  repeat' first | omega | split

theorem toy_first (b : Nat) (hb : b % 2 = 1) :
    table toy (fun _ => b) 1 = fun _ => 0 := by
  funext c
  change scan 1 toy start (pick (fun _ => b) 0 c) = 0
  rw [toy_scan]
  simp only [pick, digit, Nat.pow_zero, Nat.div_one, hb]
  repeat' first | omega | split

private theorem scan_zero (cols : List (Column 1)) :
    scan 1 cols (fun _ => 0) = fun _ => 0 := by
  induction cols with
  | nil => rfl
  | cons v vs ih =>
    change update 1 v (scan 1 vs (fun _ => 0)) = _
    rw [ih]
    funext c
    simp [update]

theorem toy_odd (b : Nat) (hb : b % 2 = 1) (j : Nat) :
    table toy (fun _ => b) (j+1) = fun _ => 0 := by
  induction j with
  | zero => exact toy_first b hb
  | succ j ih =>
    funext c
    rw [table, ih, scan_zero]

end HookLean.Carry

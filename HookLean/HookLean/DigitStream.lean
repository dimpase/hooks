import HookLean.PackedBits
import HookLean.BitModel

/-!
# Preparing target digits for sequential scans

Turn the target rows into a stream of columns by merging one row at a
time. Each merge scans its inputs from left to right and writes a new
stream of columns. There are no lookups by digit position. Only the
current column, of length at most six times the rank bound, is exposed
as a small array. The digit counter itself is charged by the consumer.
-/

namespace HookLean.Packed.Bits.Stream

/-- Prepend a row to the columns produced by the previous pass. Missing
bits are zero, as for `read`. Each old bit pays for a read, a write and
rewinding both streams. The constant covers the new bit, delimiters,
end tests and control. -/
def merge (row : Tape) : List Tape → List Tape × Nat
  | [] => ([],1)
  | c::cs =>
    let r := merge row.tail cs
    ((row.headD false :: c)::r.1, r.2 + 4*c.length + 12)

theorem merge_length (r : Tape) (cs : List Tape) : (merge r cs).1.length = cs.length := by
  induction cs generalizing r <;> simp [merge, *]

theorem merge_get (r : Tape) (cs : List Tape) (j : Nat) :
    (merge r cs).1[j]? = cs[j]?.map (fun c => r[j]?.getD false :: c) := by
  induction cs generalizing r j with
  | nil => simp [merge]
  | cons c cs ih =>
    cases j with
    | zero => simp only [merge, List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.getElem?_cons_zero, Option.map_some]
    | succ j => simp only [merge, List.getElem?_cons_succ, ih, List.getElem?_tail]

theorem merge_cost (r : Tape) (cs : List Tape) (n : Nat)
    (h : ∀ c ∈ cs, c.length = n) :
    (merge r cs).2 = (4*n+12)*cs.length + 1 := by
  induction cs generalizing r with
  | nil => simp [merge]
  | cons c cs ih =>
    rw [merge, List.length_cons, Nat.mul_succ]
    dsimp only
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)), h _ List.mem_cons_self]
    omega

/-- Process rows in reverse order. Allow four passes for staging each
input row, including rewinds, as well as the actual merge. -/
def transpose (L : Nat) : List Tape → List Tape × Nat
  | [] => (List.replicate L [], 2*L+1)
  | r::rs =>
    let t := transpose L rs
    let s := merge r t.1
    (s.1, t.2 + s.2 + 4*r.length + 6)

theorem transpose_length (L : Nat) (rs : List Tape) : (transpose L rs).1.length = L := by
  cases rs with
  | nil => simp [transpose]
  | cons r rs => rw [transpose]; exact (merge_length ..).trans (transpose_length L rs)

theorem transpose_get (L : Nat) (rs : List Tape) (j : Nat) (hj : j < L) :
    (transpose L rs).1[j]? = some (rs.map fun r => r[j]?.getD false) := by
  induction rs with
  | nil => simp [transpose, hj]
  | cons r rs ih => simp only [transpose, merge_get, ih, Option.map_some, List.map_cons]

theorem column_size (L : Nat) (rs : List Tape) :
    ∀ c ∈ (transpose L rs).1, c.length = rs.length := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have h := transpose_get L rs i (by rwa [transpose_length] at hi)
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
  rw [h, List.length_map]

/-- Budget for all the passes, including the eventual conversion of
each output column to a short array. -/
theorem transpose_cost (L : Nat) (hp : 0 < L) (rs : List Tape)
    (h : ∀ r ∈ rs, r.length ≤ L) :
    (transpose L rs).2 + (3*rs.length+4)*L + 3 ≤ 16*(rs.length+1)^2*L := by
  induction rs with
  | nil => simp only [transpose, List.length_nil]; omega
  | cons r rs ih =>
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hr := h _ List.mem_cons_self
    simp only [transpose, merge_cost _ _ _ (column_size L rs), transpose_length, List.length_cons]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc] at ih ⊢
    omega

/-- The only conversion to arrays in the output stream is by column. -/
def columns (T : Buffer) (L : Nat) : List (Array Bool) × Nat :=
  let t := transpose L (T.toList.map Array.toList)
  (t.1.map List.toArray, t.2 + (3*T.size+4)*L + 3)

theorem columns_size (T : Buffer) (L : Nat) (c : Array Bool) (hc : c ∈ (columns T L).1) :
    c.size = T.size := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa using column_size L (T.toList.map Array.toList) b hb

def view {m : Nat} (c : Array Bool) : Carry.Vec m := fun i => (c[i.val]?.getD false).toNat

/-- Pair successive columns with the counter used by the digit loop. -/
def jobs {m : Nat} (T : Buffer) (L : Nat) : List (Nat × Carry.Vec m) :=
  (columns T L).1.mapIdx fun j c => (j, view c)

theorem jobs_eq {m : Nat} (T : Buffer) (L : Nat) :
    jobs (m := m) T L = (List.range L).map (fun j => (j,read T j)) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < L
  · simp only [jobs, columns, List.getElem?_mapIdx, List.getElem?_map, transpose_get _ _ _ hj,
      List.getElem?_range hj, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    funext i
    simp only [view, read, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList]
    cases T[i.val]? <;> simp
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · simpa only [List.length_map, List.length_range] using Nat.le_of_not_gt hj
    · simpa only [jobs, columns, List.length_mapIdx, List.length_map, transpose_length]
        using Nat.le_of_not_gt hj

theorem jobs_succ {m : Nat} (T : Buffer) (L : Nat) :
    jobs (m := m) T (L+1) = jobs T L ++ [(L,read T L)] := by
  rw [jobs_eq, jobs_eq, List.range_succ, List.map_append, List.map_singleton]

theorem columns_cost {m : Nat} (b : Carry.Vec m) (L : Nat) (hp : 0 < L) :
    (columns (pack b L) L).2 ≤ 16*(m+1)^2*L := by
  have h := transpose_cost L hp ((pack b L).toList.map Array.toList) (by
    simp only [List.forall_mem_map, pack, Array.toList_ofFn, List.mem_ofFn]
    intro x hx
    obtain ⟨i,rfl⟩ := hx
    simp)
  simp only [List.length_map, Array.length_toList, pack, Array.size_ofFn] at h
  simpa only [columns, pack, Array.size_ofFn] using h

/-- Half of one full setup operation suffices for the entire transposition,
independently of the precision used to process the digit matrices. -/
theorem within_setup {m k L : Nat} (hp : 0 < L) (hm : m ≤ 6*k) (b : Carry.Vec m) :
    (columns (pack b L) L).2 ≤ BitModel.base k * L / 2 := by
  apply Nat.le_trans (columns_cost b L hp)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [Nat.mul_right_comm, Nat.mul_right_comm 16, show 16*2 = 32 by decide]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (BitModel.localBase_le k)
  unfold BitModel.localBase
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
      (Nat.le_add_right _ _))

end HookLean.Packed.Bits.Stream

namespace HookLean.Packed.Bits

/-- The same plan allowance covers both target passes and compilation.
The row buffer is used here only as a sequential input to `Stream.columns`. -/
theorem stream_setup_le {L k : Nat} (hp : 0 < L) (a b c : Paired.Axis)
    (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) (cols : Nat) :
    let s := a.length+b.length+c.length
    let t := prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)
    let w := BitModel.base k * L
    (cols+9*s)*w + (t.2 + (Stream.columns t.1 L).2) ≤ setupCharge s w cols t.2 := by
  dsimp only [setupCharge]
  rw [prepare_eq]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Stream.within_setup (k := k) hp (by omega) (Paired.rhs a b c)) _) _

end HookLean.Packed.Bits

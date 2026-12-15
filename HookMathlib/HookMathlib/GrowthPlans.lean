import HookMathlib.AffineAxis

/-!
# Fixed determinant plans for affine axes

Insertion uses only the positions in a list of legs. We can insert pairs
of intercepts and slopes first and evaluate them afterwards. This gives
one finite list of terms valid at every parameter, including repeated
coordinates.
-/

namespace HookLean.Growth
open Paired

/-- Signed insertion of a leg, retaining both intercept and slope. -/
private def rayPlace (x : Ray) (k : Nat) : List Ray → List (Nat × List Ray)
  | [] => [(k,[x])]
  | y::ys => (k,x::y::ys) :: (rayPlace x (k+1) ys).map (fun u => (u.1,y::u.2))

private def rayOrders : List Ray → List (Nat × List Ray)
  | [] => [(0,[])]
  | x::xs => (rayOrders xs).flatMap fun u => rayPlace x u.1 u.2

abbrev RayPlan := Nat × Path

def rayPlans (p : Path) : List RayPlan :=
  (rayOrders (p.map Prod.snd)).map (fun u => (u.1, (p.map Prod.fst).zip u.2))

def evalPlan (t : Nat) (u : RayPlan) := (u.1, eval u.2 t)

private theorem place_map (f : Ray → Nat) (x : Ray) (k : Nat) (xs : List Ray) :
    place (f x) k (xs.map f) = (rayPlace x k xs).map (fun u => (u.1, u.2.map f)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons y ys ih =>
    simp only [place, rayPlace, List.map_cons, List.map_map, Function.comp_def, ih]

private theorem orders_map (f : Ray → Nat) (xs : List Ray) :
    orders (xs.map f) = (rayOrders xs).map (fun u => (u.1, u.2.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [orders, rayOrders, List.map_cons, List.map_flatMap, List.flatMap_map, ih,
      place_map]

private theorem zip_map (t : Nat) (xs ys : List Ray) :
    (xs.map fun x => x.1 + t*x.2).zip (ys.map fun x => x.1 + t*x.2) = eval (xs.zip ys) t := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, List.zip_cons_cons, ih, eval]

theorem plans_eval (p : Path) (t : Nat) :
    plans (eval p t) = (rayPlans p).map (evalPlan t) := by
  let f : Ray → Nat := fun x => x.1 + t*x.2
  have h₁ : (eval p t).map Prod.fst = (p.map Prod.fst).map f := by
    simp only [eval, List.map_map, Function.comp_def, f]
  have h₂ : (eval p t).map Prod.snd = (p.map Prod.snd).map f := by
    simp only [eval, List.map_map, Function.comp_def, f]
  rw [plans, h₁, h₂, orders_map]
  simp only [rayPlans, evalPlan, List.map_map, Function.comp_def, f]
  apply List.map_congr_left
  intro x _
  rw [← zip_map, List.map_map]
  rfl

theorem eval_plan_size {p : Path} {u : RayPlan} (hu : u ∈ rayPlans p) (t : Nat) :
    size (eval u.2 t) = size (eval p t) :=
  plan_size (show evalPlan t u ∈ plans (eval p t) by
    rw [plans_eval]
    exact List.mem_map_of_mem hu)

abbrev RayTriple := RayPlan × RayPlan × RayPlan

def rayTriples (p q r : Path) : List RayTriple := pairs (rayPlans p) (pairs (rayPlans q) (rayPlans r))

def evalTriple (t : Nat) (x : RayTriple) :=
  (evalPlan t x.1, evalPlan t x.2.1, evalPlan t x.2.2)

private theorem pairs_map {α β γ δ : Type} (xs : List α) (ys : List β) (f : α → γ) (g : β → δ) :
    pairs (xs.map f) (ys.map g) = (pairs xs ys).map fun p => (f p.1, g p.2) := by
  simp only [pairs, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem triples_eval (p q r : Path) (t : Nat) :
    pairs (plans (eval p t)) (pairs (plans (eval q t)) (plans (eval r t))) =
      (rayTriples p q r).map (evalTriple t) := by
  rw [plans_eval, plans_eval, plans_eval, pairs_map, pairs_map]
  rfl

private theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {z : α × β}
    (h : z ∈ pairs xs ys) : z.1 ∈ xs ∧ z.2 ∈ ys := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,hy⟩

theorem mem_rayTriples {p q r : Path} {x : RayTriple} (h : x ∈ rayTriples p q r) :
    x.1 ∈ rayPlans p ∧ x.2.1 ∈ rayPlans q ∧ x.2.2 ∈ rayPlans r :=
  ⟨(mem_pairs h).1, mem_pairs (mem_pairs h).2⟩

theorem signedFormula_eval (p q r : Path) (t n : Nat) :
    signedFormula (eval p t) (eval q t) (eval r t) n =
      ((rayTriples p q r).map fun x =>
        (-1 : Int) ^ (x.1.1 + x.2.1.1 + x.2.2.1) *
        contribution (eval x.1.2 t) (eval x.2.1.2 t) (eval x.2.2.2 t) n).sum := by
  rw [signedFormula, sumPlans, triples_eval, List.map_map]
  rfl

end HookLean.Growth

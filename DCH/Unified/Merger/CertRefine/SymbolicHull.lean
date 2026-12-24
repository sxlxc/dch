module

public import DCH.Unified.Merger.CertRefine.PerturbBridge
public import DCH.Unified.Merger.SymbolicApply
public import DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.PerturbBridge
open DCH.Merger PerturbCmp Filter DCH.Perturb
open scoped Classical

def polyY : MvPolynomial (Fin 2 × Bool) ℝ := vy 0 - vy 1
def cmp (a b : TaggedPoint) := SymbolicCreate.symCmpX (.point a) (.point b)
def before (a b : TaggedPoint) := cmp a b != .gt

def action (p q : TaggedPoint) (tail : List TaggedPoint) : Scan.Action :=
  if cmp p q = .eq then
    if decidePred polyY ![p,q] = .gt then .dropHead else .dropNew
  else
    match tail with
    | [] => .keep
    | r::_ => if decidePred polyOrient ![p,q,r] = .lt then .keep else .dropHead

def push (p : TaggedPoint) : List TaggedPoint → List TaggedPoint
  | [] => [p]
  | q::qs => match action p q qs with
    | .keep => p::q::qs
    | .dropNew => q::qs
    | .dropHead => push p qs

def scan : List TaggedPoint → List TaggedPoint
  | [] => []
  | p::ps => push p (scan ps)

def hull (I : Inputs) := scan (List.merge (west I) (east I) before)

private theorem push_sub (p : TaggedPoint) (xs : List TaggedPoint) :
    push p xs ⊆ p::xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons q qs ih =>
    rw [push]
    cases action p q qs with
    | keep => exact List.Subset.refl _
    | dropNew => exact List.subset_cons_of_subset _ (List.Subset.refl _)
    | dropHead => intro x m; have z := ih m; simp at z ⊢; tauto

theorem scan_sub (xs : List TaggedPoint) : scan xs ⊆ xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons p ps ih => intro x m; exact List.cons_subset_cons p ih (push_sub p (scan ps) m)

private theorem sign {o : Ordering} {v : ℝ} (h : HasSign o v) :
    (o = .eq ↔ v = 0) ∧ (o = .lt ↔ v < 0) ∧ (o = .gt ↔ 0 < v) := by
  cases o <;> simp [HasSign] at h ⊢ <;> constructor <;> first | linarith | constructor <;> linarith

structure Tests (U : Finset Point) (t : Params) : Prop where
  x : ∀ a ∈ activePool U, ∀ b ∈ activePool U,
    HasSign (cmp a b) ((a.eval t).1 - (b.eval t).1)
  y : ∀ a ∈ activePool U, ∀ b ∈ activePool U,
    HasSign (decidePred polyY ![a,b]) ((a.eval t).2 - (b.eval t).2)
  turn : ∀ a ∈ activePool U, ∀ b ∈ activePool U, ∀ c ∈ activePool U,
    HasSign (decidePred polyOrient ![a,b,c]) (orientReal (a.eval t) (b.eval t) (c.eval t))

theorem tests (U : Finset Point) : ∀ᶠ t in levels, Tests U t := by
  have y : ∀ᶠ t in levels, ∀ a ∈ activePool U, ∀ b ∈ activePool U,
      HasSign (decidePred polyY ![a,b]) ((a.eval t).2 - (b.eval t).2) := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => ?_
    filter_upwards [decidePred_sound polyY ![a,b]] with t h
    simpa [evalPoly,polyY,vy] using h
  filter_upwards [SymbolicCreate.symCmpX_points_agree U,y,SymbolicApply.symOrient_agrees U]
    with t hx hy ho
  exact ⟨fun a ha b hb => hx a b ha hb,hy,ho⟩

variable {U : Finset Point} {t : Params}

theorem Tests.action_eq (h : Tests U t) (p q : TaggedPoint) (xs : List TaggedPoint)
    (hp : p ∈ activePool U) (hq : q ∈ activePool U) (pool : ∀ x ∈ xs, x ∈ activePool U) :
    action p q xs = Scan.action (p.eval t) (q.eval t) (xs.map (TaggedPoint.eval t)) := by
  have x := (sign (h.x _ hp _ hq)).1.trans sub_eq_zero
  have y := (sign (h.y _ hp _ hq)).2.2.trans sub_pos
  unfold action Scan.action
  simp only [x,y]
  split
  · split <;> split <;> first | rfl | linarith
  cases xs with
  | nil => rfl
  | cons r rs =>
    have e : decidePred polyOrient ![p,q,r] = .lt ↔ Scan.strictTurn (p.eval t) (q.eval t) (r.eval t) := by
      rw [(sign (h.turn _ hp _ hq _ (pool r List.mem_cons_self))).2.1]
      unfold orientReal Scan.strictTurn
      constructor <;> intro z <;> linarith
    simp only [List.map_cons,e]

theorem Tests.push_eq (h : Tests U t) (p : TaggedPoint) (xs : List TaggedPoint)
    (hp : p ∈ activePool U) (pool : ∀ x ∈ xs, x ∈ activePool U) :
    (push p xs).map (TaggedPoint.eval t) =
      (Scan.push (p.eval t) (xs.map (TaggedPoint.eval t))).1 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have tail := fun x (m : x ∈ qs) => pool x (.tail _ m)
    rw [push,List.map_cons,Scan.push,← h.action_eq p q qs hp (pool q List.mem_cons_self) tail]
    cases action p q qs <;> simp [ih tail]

theorem Tests.scan_eq (h : Tests U t) (xs : List TaggedPoint)
    (inside : ∀ x ∈ xs, x ∈ activePool U) :
    (scan xs).map (TaggedPoint.eval t) = (Scan.build (xs.map (TaggedPoint.eval t))).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := fun p (m : p ∈ xs) => inside p (.tail _ m)
    rw [scan,h.push_eq x _ (inside x List.mem_cons_self) (fun p m => tail p (scan_sub xs m)),
      ih tail,List.map_cons,Scan.build]

theorem hull_certificate {I : Inputs} (legal : I.Legal) (sub : I.points ⊆ U) :
    Certificate U I (hull I) := by
  let xs := List.merge (west I) (east I) before
  have perm : xs.Perm (west I ++ east I) := List.merge_perm_append _
  have inside : ∀ x ∈ xs, x ∈ activePool U := fun x m => pool sub x (perm.mem_iff.mp m)
  refine ⟨fun x m => inside x (scan_sub xs m),?_⟩
  filter_upwards [supported U,tests U] with t ht h
  obtain ⟨hs,C,hc⟩ := ht
  have ok : (evaluated t I).Legal := by
    rw [paint t I C hc]
    exact C.legal (Tie.confined _ sub) (hs.legal sub legal) _
  let leX := fun a b : Point => decide (a.1 ≤ b.1)
  have merge : xs.map (TaggedPoint.eval t) =
      List.merge (evaluated t I).left (evaluated t I).right leX := by
    apply List.map_merge
    intro a ha b hb
    have test := (sign (h.x _ (pool sub a (List.mem_append_left _ ha)) _
      (pool sub b (List.mem_append_right _ hb)))).2.2.trans sub_pos
    apply Bool.eq_iff_iff.mpr
    simp [before,leX,test]
  have sorted : (xs.map (TaggedPoint.eval t)).Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [merge]
    have l : (evaluated t I).left.Pairwise (fun a b => a.1 ≤ b.1) := by
      rw [ok.1]; exact (upperChain_increasing _).imp fun z => z.le
    have r : (evaluated t I).right.Pairwise (fun a b => a.1 ≤ b.1) := by
      rw [ok.2]; exact (upperChain_increasing _).imp fun z => z.le
    simpa [leX] using List.pairwise_merge (le:=leX)
      (by simp [leX]; exact fun _ _ _ => le_trans)
      (by simpa [leX] using fun (p q : Point) => le_total p.1 q.1)
      _ _ (by simpa [leX] using l) (by simpa [leX] using r)
  change (scan xs).map _ = _
  rw [h.scan_eq xs inside,Scan.build_correct sorted,Inputs.visible]
  congr 1
  ext p
  simpa [evaluated,Inputs.points] using (perm.map (TaggedPoint.eval t)).mem_iff (a:=p)

theorem hull_visible {I : Inputs} (legal : I.Legal) : decode (hull I) = I.visible :=
  visible (Finset.Subset.refl _) (hull_certificate legal (Finset.Subset.refl _))

theorem hull_report {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    (legal : I.Legal) (edit : LegalReplace I side p L) :
    delta (hull I) (hull (I.replace side p L)) = I.report (I.replace side p L) := by
  rw [delta,hull_visible legal,hull_visible edit.result]; rfl

end DCH.Unified.Merger.CertRefine.PerturbBridge

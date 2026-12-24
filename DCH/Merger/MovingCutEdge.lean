module

public import DCH.Merger.ClipOwnership
import Mathlib.Tactic

/-! Numerical cutting points on an original edge after shrinking the
outer chain. The two possible cutting lines come directly from its
endpoint ownership records. Strict crossings use one affine division. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical
variable {T : Finset Point} {H : Finset Shortcut}
local notation "B" => clippedRegion (upperClosure T) H

theorem MarkedVertex.project_mem {v : MarkedVertex} (valid : v.Valid H) (vert : v.p ∈ upperVertices T)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun s => s.extent (upperClosure T))) : v.project ∈ B := by
  cases o : v.owner with
  | none =>
    refine mem_clippedRegion.mpr ⟨by simpa [project,o] using vert.1,?_⟩
    intro h hh
    simp only [project,o]
    exact le_of_not_gt (fun lt => by simpa [o] using (valid h).mpr ⟨hh,lt⟩)
  | some k =>
    obtain ⟨mem,above⟩ := (valid k).mp o
    have ex : v.p.1 ∈ k.extent (upperClosure T) := by
      obtain ⟨z,hz,cl⟩ := vert.1
      exact ⟨z,above.le.trans hz,cl⟩
    rw [←k.extent_survives mem sep] at ex
    change (v.p.1,k.height v.p.1) ∈ B at ex
    simpa [project,o] using ex

theorem MarkedVertex.projection_top {v : MarkedVertex} (valid : v.Valid H) (vert : v.p ∈ upperVertices T)
    {p : Point} (inside : p ∈ B) (col : p.1=v.p.1) : p.2 ≤ v.project.2 := by
  cases o : v.owner with
  | none =>
    have h := (mem_clippedRegion.mp inside).1
    have high := upperVertex_top vert (show (v.p.1,p.2) ∈ upperClosure T from by simpa [←col] using h)
    simpa [project,o] using high
  | some k =>
    have h := (mem_clippedRegion.mp inside).2 k ((valid _).mp o).1
    simpa [project,o,col] using h

def Edge.cross (e : Edge) (k : Shortcut) : Option Point :=
  let m := edgeSlope e.l e.r
  let n := edgeSlope k.left k.right
  let x := (k.left.2-n*k.left.1-e.intercept)/(m-n)
  if m≠n ∧ e.l.1<x ∧ x<e.r.1 then some (x,edgeHeight e.l e.r x) else none

theorem Edge.cross_spec {e : Edge} {k : Shortcut} {p : Point} : e.cross k = some p ↔
    e.l.1 < p.1 ∧ p.1 < e.r.1 ∧ p.2=edgeHeight e.l e.r p.1 ∧ p.2=k.height p.1 ∧
    edgeSlope e.l e.r ≠ edgeSlope k.left k.right := by
  let m := edgeSlope e.l e.r
  let n := edgeSlope k.left k.right
  let b := k.left.2-n*k.left.1
  let x := (b-e.intercept)/(m-n)
  have ef (y : ℝ) : edgeHeight e.l e.r y=m*y+e.intercept := by dsimp [m,edgeHeight,intercept]; ring
  have kf (y : ℝ) : k.height y=n*y+b := by dsimp [n,b,Shortcut.height]; ring
  have form (hne : m ≠ n) (y : ℝ) : edgeHeight e.l e.r y=k.height y ↔ y=x := by
    rw [ef,kf,show x=(b-e.intercept)/(m-n) from rfl,eq_div_iff (sub_ne_zero.mpr hne)]
    constructor <;> intro h <;> linarith
  change (if m≠n ∧ e.l.1<x ∧ x<e.r.1 then some (x,edgeHeight e.l e.r x) else none)=_ ↔ _
  constructor
  · split
    next h => rintro ⟨⟩; exact ⟨h.2.1,h.2.2,rfl,(form h.1 x).mpr rfl,h.1⟩
    next => simp
  · rintro ⟨l,r,roof,hit,ne⟩
    have eq := (form ne p.1).mp (roof.symm.trans hit)
    rw [←eq]
    change m≠n at ne
    simp [ne,l,r,←roof]

theorem Edge.cross_mem {e : Edge} (he : e ∈ edges (UpperChain T)) {k : Shortcut} (hk : k ∈ H)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun s => s.extent (upperClosure T))) {z : Point} (hit : e.cross k=some z) :
    z ∈ B := by
  obtain ⟨l,r,y,h,_⟩ := cross_spec.mp hit
  have top := (graph_roof (upperChain_increasing T) z).mp ⟨e,he,⟨l.le,r.le⟩,y⟩
  have orig : z ∈ upperClosure T := closure_iff_roof.mpr ⟨top.1,top.2.le⟩
  have ex : z.1 ∈ k.extent (upperClosure T) := by change (z.1,k.height z.1) ∈ upperClosure T; rwa [←h]
  rw [←k.extent_survives hk sep] at ex
  change (z.1,k.height z.1) ∈ B at ex
  rwa [←h] at ex

theorem on_outer_of_active {p : Point} (vertex : p ∈ ClippedChain T H) (k : Shortcut) (mem : k∈H)
    (active : p.2=k.height p.1) (sep : (H : Set Shortcut).PairwiseDisjoint (fun s => s.extent (upperClosure T))) :
    p ∈ upperHull T := by
  rw [upperHull,frontier,(isClosed_upperClosure T).closure_eq]
  refine ⟨(mem_clippedRegion.mp vertex.1).1,?_⟩
  intro inside
  let F := fun x : ℝ => (x,k.height x)
  have opened : IsOpen (F ⁻¹' interior (upperClosure T)) := isOpen_interior.preimage (continuous_id.prodMk k.continuous_height)
  have here : p.1 ∈ F ⁻¹' interior (upperClosure T) := by change (p.1,k.height p.1) ∈ interior (upperClosure T); rwa [←active]
  obtain ⟨ε,positive,ball⟩ := Metric.isOpen_iff.mp opened p.1 here
  have before : p.1-ε/2 ∈ k.extent (upperClosure T) := by
    change (p.1-ε/2,k.height (p.1-ε/2)) ∈ upperClosure T
    exact interior_subset (ball (a:=p.1-ε/2) (by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith))
  have after : p.1+ε/2 ∈ k.extent (upperClosure T) := by
    change (p.1+ε/2,k.height (p.1+ε/2)) ∈ upperClosure T
    exact interior_subset (ball (a:=p.1+ε/2) (by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith))
  exact k.no_vertex_between mem sep vertex before after (by linarith) (by linarith)

theorem Edge.cutting_owner {e : Edge} {p : Point} (v : p ∈ ClippedChain T H) (he : e ∈ edges (UpperChain T))
    (left : e.l.1 < p.1) (right : p.1 < e.r.1) (roof : p.2=edgeHeight e.l e.r p.1)
    {k : Shortcut} (mem : k∈H) (hit : p.2=k.height p.1)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun s => s.extent (upperClosure T))) :
    e.cross k=some p ∧ (k.height e.l.1 < e.l.2 ∨ k.height e.r.1 < e.r.2) := by
  let m := edgeSlope e.l e.r
  let n := edgeSlope k.left k.right
  have diff (x : ℝ) : edgeHeight e.l e.r x - k.height x = (m-n)*(x-p.1) := by
    dsimp [m,n,edgeHeight,Shortcut.height] at roof hit ⊢
    nlinarith only [roof,hit]
  have src := edge_shape (upperChain_increasing T) he
  have w := left.trans right
  have ends : e.l ∈ upperVertices T ∧ e.r ∈ upperVertices T := by
    refine ⟨mem_upperChain.mp src.1,?_⟩
    rcases src.2 with eq|adj
    · exact eq ▸ mem_upperChain.mp src.1
    · exact mem_upperChain.mp (List.mem_toFinset.mp adj.2.1)
  have ll : edgeHeight e.l e.r e.l.1=e.l.2 := by simp [edgeHeight]
  have rr := (Edge.on_right (e:=e) (.inl w)).2.symm
  have neq : m ≠ n := by
    intro eq
    have onL : e.l.1 ∈ k.extent (upperClosure T) := by
      have same := diff e.l.1
      rw [ll,eq,sub_self,zero_mul] at same
      change (e.l.1,k.height e.l.1) ∈ upperClosure T; rw [←sub_eq_zero.mp same]; exact ends.1.1
    have onR : e.r.1 ∈ k.extent (upperClosure T) := by
      have same := diff e.r.1
      rw [rr,eq,sub_self,zero_mul] at same
      change (e.r.1,k.height e.r.1) ∈ upperClosure T; rw [←sub_eq_zero.mp same]; exact ends.2.1
    exact k.no_vertex_between mem sep v onL onR left right
  refine ⟨cross_spec.mpr ⟨left,right,roof,hit,neq⟩,?_⟩
  rcases lt_or_gt_of_ne neq with lt|gt
  · have pos := mul_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr left)
    rw [←diff,ll] at pos
    exact .inl (sub_pos.mp pos)
  · have pos := mul_pos (sub_pos.mpr gt) (sub_pos.mpr right)
    rw [←diff,rr] at pos
    exact .inr (sub_pos.mp pos)

end DCH.Merger.Overlay

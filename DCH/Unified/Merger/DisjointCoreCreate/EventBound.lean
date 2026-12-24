module
public import DCH.Unified.Merger.DisjointCoreCreate.EventMeet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive Bridge Set SymbolicCreate
namespace Anchors

variable {S T : Finset Point} {G : Finset Shortcut} {z : ℝ} {a u v b : Point}
  {p q r s : Loc} {t : Params}

theorem Intersection.excludes (c : Intersection S T a u v b z) {w : Point}
    (m : w ∈ upperVertices S) : w.1 ≠ z := by
  rintro rfl
  exact c.first.2.not_ge (c.inner.2.2.2 w m c.first.1)

theorem Intersection.edge (c : Intersection S T a u v b z)
    (e : EdgeEquality S T G) (eq : e.point.1 = z) :
    e.l = a ∧ e.r = u ∧ e.point ∈ segment ℝ v b := by
  have same : (e.l,e.r) = (a,u) := by
    by_contra ne
    rcases edges_ordered upperVertex_x_injective e.edge c.inner ne with l|h
    · exact c.first.1.not_ge (eq.symm.le.trans (e.column.2.le.trans l))
    exact e.column.1.not_ge (eq.le.trans (c.first.2.le.trans h))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  have on_ : e.point.2 = edgeHeight e.l e.r e.point.1 := by
    have line {l r w : Point} (lt : l.1 < r.1) (h : w ∈ segment ℝ l r) :
        w.2 = edgeHeight l r w.1 := by
      obtain ⟨i,j,_,_,add,rfl⟩ := h
      change i*l.2+j*r.2 = edgeHeight l r (i*l.1+j*r.1)
      unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr lt).ne']
      linear_combination l.1 * r.2 * -add + l.2 * r.1 * add
    exact line e.edge.2.2.1 e.along
  subst z
  exact ⟨rfl,rfl,openSegment_subset_segment ℝ _ _
    (mem_openSegment_of_edgeHeight c.second.1 c.second.2 (on_.trans c.heights))⟩

def endpoint (hi : Bool) (p q : Loc) := if hi then p else q
def meetSpec (hi : Bool) (p q r s : Loc) : EndSpec := ⟨.equality,endpoint hi p q,r,s,none,none⟩
def pointSpec (hi : Bool) (p q : Loc) (hitA hitB : Option Loc) : EndSpec :=
  ⟨.established,endpoint hi p q,p,q,hitA,hitB⟩

def Faithful (I : Inputs) (d : Bool) (t : Params) (S T : Finset Point) (G : Finset Shortcut) :=
  ∃ Q : Finset (PointCertificate S T G), PointCertificate.Maximal Q ∧
    ∀ m ∈ MergerInit.greedy none (MergerInit.Ray.stream I d),
      ∃ c ∈ Q, MergerInit.Agrees I.points t m (.ofCertificate c)

def Good (I : Inputs) (d : Bool) (t : Params) (S T : Finset Point) (z : ℝ) (hi : Bool) (out : EndSpec) :=
  ∀ {G : Finset Shortcut}, Faithful I d t S T G → ∀ (e : SiteEnd S T G), e.point.1 = z →
    ∀ i j, (out.data i j).matches t hi e

theorem meet_good {I : Inputs} {d : Bool} (hi : Bool)
    (c : Intersection S T (p.eval t) (q.eval t) (r.eval t) (s.eval t) z) :
    Good I d t S T z hi (meetSpec hi p q r s) := by
  intro G _ e eq i j
  cases e with
  | selected d => exact (c.excludes d.rays.vertex eq).elim
  | equality e =>
    obtain ⟨l,h,on_⟩ := c.edge e eq
    exact ⟨rfl,by rw [l,h];cases hi <;> rfl,⟨i,r,s,none,none,none⟩,rfl,c.outer,on_⟩

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate

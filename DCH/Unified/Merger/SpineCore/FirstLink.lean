module
public import DCH.Unified.Merger.SpineCore.Obstruction
public import DCH.Unified.Merger.SpineCore.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow Overlay
open DCH.JoinDelete.Physical (Directory)

variable {τ : Params} {I J : Inputs} {x : Data} {h : Heap} {c : Columns}

theorem end_by (cert : Certificate τ J x) (ok : J.Legal) (geo : Geometry τ J x h c)
    {z : SiteData} {d : Bool} {a : ℝ}
    (mem : z ∈ History.plain x d) (kind : z.hi.kind = .equality) (le : c.hi z ≤ a) :
    EndsBy τ J x d a := by
  obtain ⟨u,hit⟩ := equality_end cert ok d mem kind
  refine ⟨z,mem,u,?_,hit⟩
  obtain ⟨seg,row,_,al,e,hi,rfl⟩ := hit
  have bounds := geo.bounds (!d)
  rw [Bool.not_not] at bounds
  have same := (bounds z mem _ _ al.low al.high).2
  rw [hi] at same
  exact same.symm.le.trans le

/-- The layout itself forces a null left field on the first bridge. -/
theorem first_null (cert : Certificate τ J x) (ok : J.Legal) (geo : Geometry τ J x h c)
    (boundary : BoundaryOwner τ J x) :
    ∃ s ∈ x.both, ∃ o ∈ s.owner, FirstBridge J (o.left.eval τ) (o.right.eval τ) ∧
      ∃ row, h.lookup o.addr = some row ∧ row 6 = .nil := by
  obtain ⟨d,s,m,o,n,_,first,miss⟩ := boundary
  have both : s ∈ x.both := by
    cases d
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ m
  obtain ⟨e,_,_,span,pre,post,_,left,_,row,lk,prev,_⟩ := geo.owners s both o n
  refine ⟨s,both,o,n,first,row,lk,?_⟩
  cases eq : pre.getLast? with
  | none => rw [prev,eq];rfl
  | some z =>
    obtain ⟨mem,kind,high⟩ := left z eq
    exact (miss _ (end_by cert ok geo mem kind (high.le.trans span.2.le))).elim

theorem forced_null {D : Directory} {r k : ℕ} {u : Name}
    (rep : SpineCoreRep D r I ∅ u k h) :
    ∃ x, Logical x I ∅ u ∧ ∀ᶠ τ in levels,
      ∃ s ∈ x.both, ∃ o ∈ s.owner, FirstBridge (painted τ I ∅) (o.left.eval τ) (o.right.eval τ) ∧
        ∃ row, h.lookup o.addr = some row ∧ row 6 = .nil := by
  obtain ⟨x,_,_,_,_,logic,_,_,ov,_⟩ := rep.layout
  refine ⟨x,logic,?_⟩
  filter_upwards [logic.cert,TieBookWrapper.padded logic.legal ∅,ov.geometry,boundary_owner logic]
    with τ cert pad geom bd
  obtain ⟨c,geo⟩ := geom _ cert
  exact first_null cert pad.legal geo bd

end DCH.Unified.Merger.SpineCore

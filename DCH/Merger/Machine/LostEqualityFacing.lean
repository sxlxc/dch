module

public import DCH.Merger.Machine.LostEqualityProjection
public import DCH.Merger.Machine.CertificateBoundaryEdges

/-! The homogeneous row written by the native crossing test is already a
line-16 endpoint. Fields 5 and 6 are the actual edited source shells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode CertificateDifference LostEquality

def crossingEnd {S V G} (e : EdgeEquality S V G) (p : Proposal) : EndRow := ⟨p.row,e.point.1,some (p.c,p.d)⟩

theorem materialize_facing {S V G} (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ k∈G,k.Local (upperClosure S) (upperClosure V)) {e : EdgeEquality S V G} {p : Proposal}
    (inc : IncidentEdges e p) (s : Mem) (stored : p.Stored s.heap) (at_ : s.reg 36=.ptr p.row) (nil_ : s.reg 5=.nil) :
    ∃ t, (materialize.code 5).Runs s t materialize.cost s.size ∧ t.heap.keys=s.heap.keys ∧
      t.reg 18=.ptr p.row ∧ (crossingEnd e p).Stored t.heap ∧ Facing e (crossingEnd e p).pair ∧
      (∀ a f,a≠p.row ∨ f≠0 ∧ f≠7 → read t.heap a f=read s.heap a f) := by
  have meets := (p.hit_iff.mp (inc.hit gp dis cuts)).2
  obtain ⟨t,run,keys,id,cols,keep,_⟩ := materialize_exec p s stored at_ nil_
  refine ⟨t,(materialize.sound 5 run).1,keys,by simpa [show ∃ x,p.edges.Meets x from ⟨_,meets⟩] using id,
    ⟨cols _ meets,?_⟩,⟨inc.opposing,inc.between⟩,keep⟩
  intro right
  cases right
  · exact (keep _ 5 (.inr (by decide))).trans stored.c
  · exact (keep _ 6 (.inr (by decide))).trans stored.d

end DCH.Merger.Physical.PaperReplace.EqualityIndex

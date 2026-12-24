module

public import DCH.Merger.Machine.ReplaceGapPairs

/-! Exact accounting of the mixed-edge records after all searches.
Only a surviving gap or a common tag outside the request set can
use the prior facing pair. All other records are supplied by writes
in the executed finite, ray and gap passes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical


variable {I : Inputs} {d : Bool} {p : Point} {L pre post : List Point} {W : Context} {h k : Storage}
local notation "K" => I.replace d p L

def Unvisited (I J : Inputs) (p : Point) (e : Point×Point) :=
  (∃z∈J.eventSet,z∉requests I J p ∧ RequestQueue.partner J z=e) ∨
  (gapPartner I e ∧ gapPartner J e)

theorem batch_pairs {h₁ h₂ qs fs rs now job dir source}
    (fin : History W (K) h h₁ qs fs) (rays : Results W I (K) p now h₁ h₂ allRays rs)
    (gap : GapResult W I (K) post h₂ k job)
    (legal : LegalReplace I d p L) (gone : p∉(K).points) (cut : I.visible=pre++p::post)
    (gp : GeneralPosition (K).points) (layout : ArcLayout (K) W)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (sc : Scheduled W I (K) p source qs) (cur : Correct (K) now) (rows : RayScan.Layout W I (K) dir now)
    (v : ArcState I (K) W h) :
    ArcPass I (K) W h k ∧
      ∀e,PublicArc (K) e → ResidentPair (K) W.xs W.room k e ∨ Unvisited I (K) p e := by
  obtain ⟨one,queued⟩ := finite_pairs fin legal gone cut gp layout lg rg sc.issued sc.valid v
  obtain ⟨two,ray⟩ := ray_pairs rays legal gone cut gp layout lg rg rows one.state
  obtain ⟨three,last⟩ := gap_pairs gap legal gone cut layout two.state
  refine ⟨one.thenPass (two.thenPass three),?_⟩
  intro e m
  rcases m.owner legal.result gp layout.exclusive_ with ⟨z,mz,rfl⟩|end_
  · by_cases req : z∈requests I (K) p
    · refine .inl (three.keep _ m ?_)
      by_cases finite : z.tag=.finite
      · obtain ⟨q,mq,rfl⟩ := sc.complete z req finite
        exact two.keep _ m (queued q mq)
      · obtain ⟨i,mi,r,mr,rfl⟩ := ray_rows_cover legal.result gp layout.exclusive_ cur mz finite
        exact ray i mi r (Option.filter_eq_some_iff.mpr ⟨mr,decide_eq_true req⟩)
    · exact .inr (.inl ⟨_,mz,req,rfl⟩)
  · exact (last e end_).imp_right (fun prev => .inr ⟨prev,end_⟩)

theorem Unvisited.common (legal : LegalReplace I d p L)
    (ok : I.Legal) (gp : GeneralPosition I.points) (gp' : GeneralPosition (K).points)
    (ex : exclusive I) (ex' : exclusive (K)) {e} (same : Unvisited I (K) p e) : PublicArc I e := by
  rcases same with ⟨z,m,quiet,rfl⟩|⟨gap,_⟩
  · have held : z∈I.eventSet \ EventIndex.removeTags I (K) p :=
      (EventIndex.untouched_sets I (K) p).symm ▸ Finset.mem_sdiff.mpr ⟨m,quiet⟩
    have edge := RequestQueue.partner_spec ok gp ex (Finset.mem_sdiff.mp held).1
    rw [←(EventIndex.replacement_delta ok legal gp gp' ex ex').2.2 _ held]
    exact ⟨edge.1,edge.2.2⟩
  · exact ⟨gap.1,gap.2.1⟩

end DCH.Merger.Physical.PaperReplace

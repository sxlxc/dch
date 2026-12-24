module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartArchive

/-! No directed side event can be inside a strip whose two end
crossings are proper. This initializes the four ray slots empty. Their
search fingers still have to be initialized on the source chains. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

variable {e f : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset G}
    {x y : EdgeEquality (I.side d).toFinset (I.side (!d)).toFinset K}
    {ss : Sites tab (.equality e) (.equality f)}
    {rr : Opposite (K:=K) other ss.bands}

private theorem no_side {U W : Finset Point} {e f : EdgeEquality U W G}
    {x y : EdgeEquality W U K} (w : Strip e f x y)
    (range : ∀k : EdgeEquality U W G,k.point.1∈Set.Icc e.point.1 f.point.1) (left : Bool) :
    sideHit (UpperChain U) (UpperChain W) left=none := by
  cases hit : sideHit (UpperChain U) (UpperChain W) left with
  | none => rfl
  | some z =>
    have mem := gate_side_mem.mpr hit
    have pos := gate_range w range (.side left z) mem
    obtain ⟨_,⟨⟨p,mp,lp⟩,q,mq,hq⟩⟩ := w.domains _ pos
    obtain ⟨tip,atEnd,_,_,eq⟩ := (sideHit_spec.mp hit).2
    obtain ⟨_,bound⟩ := (endpoint_spec ..).mp atEnd
    change p.1<z.point.1 at lp
    change z.point.1<q.1 at hq
    rw [eq] at lp hq
    cases left
    · exact (hq.not_ge (bound q (upperVertices_subset _ (mem_upperChain.mp mq)))).elim
    · exact (lp.not_ge (bound p (upperVertices_subset _ (mem_upperChain.mp mp)))).elim

theorem empty_rays (ok : Exchange.Ready s r) : RayScan.Correct I (fun _ => none) := by
  obtain ⟨e,f,x,y,rfl,rfl,w,all_,others⟩ := ok.boundaries
  have back : ∀k : EdgeEquality V S K,k.point.1∈Set.Icc x.point.1 y.point.1 := by
    rw [w.lo,w.hi]
    exact others
  rintro ⟨g,l⟩
  change none=sideHit (UpperChain (I.side g).toFinset) (UpperChain (I.side (!g)).toFinset) l
  by_cases h : g=d
  · subst g
    exact (no_side w.flip back l).symm
  · have he : g=(!d) := by exact Bool.eq_not_of_ne h
    rw [he,Bool.not_not]
    exact (no_side w all_ l).symm

theorem finite (ok : Exchange.Ready s r) (legal : I.Legal) :
    finiteTags I=I.eventSet := by
  apply Finset.filter_true_of_mem
  intro z m
  rcases ((eventSet_spec legal (by
    have h := ok.geometry.gp
    cases d
    · rwa [Inputs.points,Finset.union_comm]
    · exact h) (by
      have h := ok.geometry.dis
      cases d
      · exact h.symm
      · exact h)).1 z).mp m with hit|⟨l,tag,side⟩
  · exact hit.1
  rcases side with side|side
  · have no : none=issued I false l := empty_rays (I:=I) (d:=d) ok (false,l)
    cases no.trans (sideHit_spec.mpr ⟨tag,side⟩)
  · have no : none=issued I true l := empty_rays (I:=I) (d:=d) ok (true,l)
    cases no.trans (sideHit_spec.mpr ⟨tag,side⟩)

end Startup

end DCH.Merger.Physical.PaperReplace

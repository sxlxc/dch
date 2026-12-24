module

public import DCH.Merger.ScanContact
public import DCH.Merger.Machine.ScanSourceTape
public import DCH.Merger.Machine.LostEqualityFaceGeometry
public import DCH.Merger.Machine.BridgeFiniteSupportGeometry

/-! Return the four actual shell addresses at the stopped cursors.
The proposal is proof data used to identify the pointer quadruple. Its
address field is irrelevant until publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Capture RayScan RepairBatch CertificateEventDelta
open Overlay CertificateDifference Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {L : List Point} {q : Point}
  {xs ys : List Physical.Cell} {a b : Physical.Cell}

variable {src : Bool→List Physical.Cell} {p : Proposal} {d : Bool}
  {sta : EdgeTape (UpperChain S) EdgeLabels} {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}

structure CrossingImage (src : Bool→List Physical.Cell) (p : Proposal) (q : Point) : Prop where
  pair : Sweep.SourcePair (src false) (src true) p
  hit : p.edges.Meets q.1
  height : q.2=edgeHeight p.a.point p.b.point q.1

theorem crossing_image {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (pts : ∀g,(src g).map Physical.Cell.point=UpperChain (J.side g).toFinset)
    (tag : finiteTag q∈finiteTags J) : ∃e,CrossingImage src e q := by
  obtain ⟨ev,fin⟩ := Finset.mem_filter.mp tag
  obtain ⟨ticket,_,id,col,hit,pair⟩ := SupportSeek.target ok gp ex src pts ev fin 0
  change ticket.x=q.1 at col
  have h := congrArg (fun w : Tagged => w.point.2) id
  change edgeHeight ticket.proposal.a.point ticket.proposal.b.point ticket.x=q.2 at h
  rw [col] at h hit
  exact ⟨_,pair,hit,h.symm⟩

open SupportSeek (low high)

theorem CrossingImage.side (c : CrossingImage src p q) (g : Bool) :
    Sweep.SourceEdge (src g) (low p g) (high p g) ∧
    q.1∈Set.Ioo (low p g).point.1 (high p g).point.1 ∧
    q.2=edgeHeight (low p g).point (high p g).point q.1 := by
  cases g
  · exact ⟨c.pair.left,c.hit.1.1,c.height⟩
  · exact ⟨c.pair.right,c.hit.1.2,c.height.trans c.hit.2.1⟩

theorem CrossingImage.label {t : EdgeTape L EdgeLabels} {z : EdgeLabels}
    (c : CrossingImage src p q) (g : Bool) (pts : (src g).map Physical.Cell.point=UpperChain S)
    (sub : ∀x∈L,x∈upperClosure S) (tape : OriginTape (src g) t) (at_ : t.At q z) :
    z.choose q.1=namesOf (low p g) (high p g) := by
  obtain ⟨source,col,height⟩ := c.side g
  exact tape.identify sub at_ source (source_adjacent source pts col) col height

def readContact (d : Bool) (x : ℝ) (st mv : EdgeLabels) : Option Shells := do
  let (i,j) ← st.choose x
  let (u,v) ← mv.choose x
  return if d then ⟨i,j,u,v⟩ else ⟨u,v,i,j⟩

structure SourceTapes (src : Bool→List Physical.Cell) (d : Bool)
    (sta : EdgeTape (UpperChain S) EdgeLabels) (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels) : Prop where
  fixed : (src (!d)).map Physical.Cell.point=UpperChain S
  edited : (src d).map Physical.Cell.point=UpperChain T
  first : OriginTape (src (!d)) sta
  second : OriginTape (src d) mov

theorem SourceTapes.contact {st mv : EdgeLabels}
    (tapes : SourceTapes src d sta mov) (c : CrossingImage src p q)
    (si : sta.At q st) (so : mov.At q mv) : readContact d q.1 st mv=some (shells p) := by
  have left := c.label (!d) tapes.fixed (fun _ m => (mem_upperChain.mp m).1) tapes.first si
  have sub : ∀z∈UpperChain (discretize T G), z∈upperClosure T := by
    intro z m
    have known : z∈upperClosure (discretize T G) := (mem_upperChain.mp m).1
    rw [discretize_exact] at known
    exact (mem_clippedRegion.mp known).1
  have right := c.label d tapes.edited sub tapes.second so
  unfold readContact
  rw [left,right]
  cases d <;> rfl

end DCH.Merger.Physical.PaperReplace.EqualityIndex

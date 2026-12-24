module

public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanMargins

/-! A router on the two incident edge tapes. At a border it
reuses the old public and private addresses. In the interior it reads
the four real shell pointers identified by the two cursors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value

open CertificateDifference (Proposal)
variable {src : Bool→List Physical.Cell} {edges : Point→Proposal}

theorem router_fits (r : Router) (tapes : SourceTapes src r.side sta mov) (width : r.lo<r.hi)
    (selected : Point→ℕ) (slots : r.slots=(UpperChain S).toArray.map selected)
    (vertex : ∀ c : PointCertificate S T G,value (.selected c)=selectedRef (selected c.origin))
    (end_ : r.Borders value)
    (inside : ∀ e : EqEnd, r.lo<e.point.1 → e.point.1<r.hi →
      CrossingImage src (edges e.point) e.point ∧ value (.equality e)=.crossing (shells (edges e.point))) :
    Router.Fits r sta mov value := by
  constructor
  · intro c i bound eq
    rw [vertex,eq,Router.choose,slots]
    simp [bound]
  intro e pos z found
  rcases pos.1.eq_or_lt with eq|lo
  · rw [end_.left e eq.symm]
    simp [Router.cross,eq]
  rcases pos.2.eq_or_lt with eq|hi
  · rw [end_.right e eq]
    simp [Router.cross,eq,width.not_ge]
  obtain ⟨st,mv,rfl,first_,second⟩ := found
  obtain ⟨cross,point⟩ := inside e lo hi
  rw [point]
  have reply := tapes.contact cross first_ second
  simp [Router.cross,lo.not_ge,hi.not_ge,reply]

theorem source_inside (owner : SiteKey→ℕ) (pub faces : Point→EndRow) (edges : Point→Proposal)
    {lo hi : ℝ} (e : EqEnd) (l : lo<e.point.1) (h : e.point.1<hi) :
    sourceRef owner pub faces edges lo hi (.equality e)=.crossing (shells (edges e.point)) := by
  simp [sourceRef,requestAt,crossingOf,ownerKey,takeInside,l,h]

theorem same_port (owner : SiteKey→ℕ) (pub faces : Point→EndRow)
    {old : SiteEnd S V G} {new : End} (same : ownerKey new=ownerKey old) :
    endPort owner pub faces new=endPort owner pub faces old := by
  cases new <;> cases old <;> simp only [ownerKey,Sum.inl.injEq,Sum.inr.injEq] at same
  · simp [endPort,ownerKey,same]
  · cases same
  · cases same
  · simp [endPort,ownerKey,same]

end DCH.Merger.Physical.PaperReplace.EqualityIndex

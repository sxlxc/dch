module

public import DCH.Merger.DirectWindows
public import DCH.Merger.Machine.ScanSourcePair
public import DCH.Merger.Machine.LostEqualityRequests

/-! Read a guard from the returned splitter offset, or read the
two supporting pairs from the stopped edge cursors. The callback only
accepts an open-interval crossing. At the ends it reuses the saved ports. -/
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

structure Router where
  side : Bool
  slots : Array ℕ
  lo : ℝ
  hi : ℝ
  left : EndPort
  right : EndPort

def selectedRef (addr : ℕ) : PhaseRef := .known ⟨addr,.nil,.nil⟩

def Router.choose (r : Router) (i : ℕ) : Option PhaseRef :=
  (r.slots[i]?).map selectedRef

def Router.cross (r : Router) (pt : Option Point) (z : Option (EdgeLabels × EdgeLabels)) :
    Option PhaseRef := do
  let q ← pt
  if q.1≤r.lo then return .known r.left
  if r.hi≤q.1 then return .known r.right
  let (a,b) ← z
  let shells ← readContact r.side q.1 a b
  return .crossing shells

/-- The simulation map is only consulted in proofs. The code reads
slots by the absolute index already present in the splitter and uses
the returned labels for an equality. -/
structure Router.Fits (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels) (value : End → PhaseRef) : Prop where
  pivot : ∀(c : PointCertificate S T G) i (bound : i<(UpperChain S).length), c.origin=(UpperChain S)[i] →
    route.choose i=some (value (.selected c))
  found : ∀e : EqEnd, e.point.1∈Set.Icc route.lo route.hi → ∀z,sta.Identifies mov e.point z →
    route.cross (some e.point) z=some (value (.equality e))

variable {route : Router} {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {bs : List (StoredBand S T G)} {work : ℕ} {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es}
  {rs : List (ScanReply EdgeLabels EdgeLabels)}
local notation "fits_" => Router.Fits route sta mov value
local notation "emit_" => fun b => packetBand value (SiteBand.ordinary (StoredBand.band b))

theorem Router.Fits.atIndex (fit : fits_) {t : Slice Input}
    {w : PointCertificate S T G} {i : ℕ} {h : i<t.size}
    (data : t.data=table.data) (same : w.origin=(t.get i h).p) :
    route.choose (t.first+i)=some (value (.selected w)) := by
  obtain ⟨bound,eq⟩ := CandidateFrame.at_point data i h
  exact fit.pivot _ _ bound (same.trans eq)

theorem Router.Fits.hits (fit : fits_) {lo hi : ℝ} {v : Input} {e g : EqEnd} {r : Reply}
    (left : route.lo≤lo) (right : hi≤route.hi)
    (found : Discovered W lo v.p.1 hi e g)
    (ok : ScanReply.Correct sta mov r (PhaseEvent.inverted lo hi v e g)) :
    route.cross r.answer.left r.left=some (value (.equality e)) ∧
    route.cross r.answer.right r.right=some (value (.equality g)) := by
  rw [ok.1]
  have mid := (found.left.2.trans found.right.1).le
  exact ⟨fit.found _ ⟨left.trans found.left.1,mid.trans (found.right.2.trans right)⟩ _ ok.2.1,
    fit.found _ ⟨(left.trans found.left.1).trans mid,found.right.2.trans right⟩ _ ok.2.2⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex

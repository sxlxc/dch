module

public import DCH.Merger.ReverseInterval

public import DCH.Merger.Machine.ReverseCoreCall
public import DCH.Merger.Machine.ReverseCrossRegistry
public import DCH.Merger.Machine.StationExecution

/-! Compose acquisition, forward scan, Phase II on the closed intervals
and on the two old guard margins, and return. Only the packet list actually produced by the
forward scan is used for reverse refinement and publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Reestablish Overlay OracleArray TreeSplitter
open scoped Classical

variable {S T V : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd S T G
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K
local notation "rows_" => HeldSegment S K tab
variable {encode : SiteEnd S T G → PhaseRef} {raw bands : List (SiteBand S T G)}
local notation "enc" => packetBand encode

variable {table : CandidateTable S} {oldTab : CandidateTable V} {p q : SiteEnd S V G}

def dualRun (book : StationStore) (ids : Array ℕ) (k : Mem) (l r : Point)
    (sta : EdgeTape (UpperChain S) EdgeLabels) (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray (UpperChain (discretize T G)))
    (K : Finset Shortcut) (tab : CandidateTable T) (aux : ReverseFingers) (back : A)
    (view : SpliceView) (old : List (HeldSegment S K oldTab)) (read : GuardAccess)
    (built : List (HeldSegment S K tab))
    (t v : Mem) (d : Bool) (res : CallResult (StreamState d))
    (record : Router → SourceStream → Prop := fun _ _ => True) : Prop :=
  let found := nearStations book d ids (k.reg 60) (k.reg 61) l r
  let outside := readOutside book d ids (k.reg 60) (k.reg 61) l r
  ∃ input bs src forward reverse out,∃outer : Router,
    found.ret=some input ∧
    readStream input.route sta mov base valid sites arr input.head input.seeds bs src forward ∧
    SecondCall view p.point q.point old read tab (aux.reader v.heap d) back src built reverse ∧
    record input.route src ∧
    outside.ret=some outer ∧ packetRun (outer.attach src) t v d out ∧
    res=chargePass v.size reverse (chargePass v.size (found.time+outside.time) (chargePass v.size forward out))

theorem dual_run (book : StationStore) (ids : Array ℕ) (k : Mem) (l r : Point)
    (sta : EdgeTape (UpperChain S) EdgeLabels) (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray (UpperChain (discretize T G)))
    (K : Finset Shortcut) (tab : CandidateTable T) (aux : ReverseFingers) (back : A)
    (view : SpliceView) (old : List (HeldSegment S K oldTab)) (read : GuardAccess)
    (built : List (HeldSegment S K tab))
    (t v : Mem) (d : Bool) {out : CallResult (StreamState d)} {src : PacketStream PhaseRef} {reverse : ℕ}
    (call : guardRun book ids k l r sta mov base valid sites arr bands src t v d out)
    (run : SecondCall view p.point q.point old read tab (aux.reader v.heap d) back src built reverse)
    (record : Router → SourceStream → Prop := fun _ _ => True)
    (kept : ∀router, record router (router.reframe src) := by intro; trivial) :
    dualRun book ids k l r sta mov base valid sites arr K tab aux back view old read built t v d (chargePass v.size reverse out) record := by
  obtain ⟨input,outer,_,found,rim,⟨ticks,result,pass,attach_,returned,rfl⟩,rfl⟩ := call
  exact ⟨input,bands,_,ticks,reverse,result,outer,found,pass,run,kept _,rim,by rw [attach_]; exact returned,rfl⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex

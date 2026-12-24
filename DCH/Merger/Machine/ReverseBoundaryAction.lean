module

public import DCH.Merger.ReverseInterval

public import DCH.Merger.Machine.ReverseBoundaryPackets

/-! Dispatch using only the two resolved endpoint packets, the old
guard links, and the closed interval list. In the double-cut branch
the ordinary interval list must be empty. -/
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

variable {fetch : ReadCross} {low high : Point} {d : Bool} {f : EdgeEquality S T G}
local notation "U" => discretize T G

variable {v : SpliceView} {prev : CandidateTable V} {read : GuardAccess}
  {before : List (HeldSegment S K prev)} {core out : List (HeldSegment S K tab)} {work : ℕ}

inductive BoundaryAction (v : SpliceView) (read : GuardAccess) (low high : Point)
    (before : List (HeldSegment S K prev)) :
    Option Point → Option Point → List (HeldSegment S K tab) → List (HeldSegment S K tab) → ℕ → Prop
  | closed (core : List rows_) (offL : inward v false low=false) (offR : inward v true high=false) :
      BoundaryAction v read low high before l r core core 26
  | left {hit : Point} (core : List rows_) (onL : inward v false low=true) (offR : inward v true high=false)
      (mem : m∈before) (key : m.b.point=low) (ran : OpenRead v read false m hit front n) :
      BoundaryAction v read low high before (some hit) r core (front++core) (26+n)
  | right {hit : Point} (core : List rows_) (offL : inward v false low=false) (onR : inward v true high=true)
      (mem : m∈before) (key : m.a.point=high) (ran : OpenRead v read true m hit back n) :
      BoundaryAction v read low high before l (some hit) core (core++back) (26+n)
  | both (core : List rows_) (onL : inward v false low=true) (onR : inward v true high=true)
      (ml : m∈before) (mr : n∈before) (keyL : m.b.point=low) (keyR : n.a.point=high)
      (left : OpenRead v read false m x front a) (right : OpenRead v read true n y back b) :
      BoundaryAction v read low high before (some x) (some y) core (front++(core++back)) (26+a+b)
  | joined (onL : inward v false low=true) (onR : inward v true high=true)
      (ml : m∈before) (mr : n∈before) (keyL : m.b.point=low) (keyR : n.a.point=high)
      (ran : DoubleRead v read m n result a) :
      BoundaryAction v read low high before none none [] result (26+a)

def ReadBoundaries (v : SpliceView) (read : GuardAccess) (low high : Point)
    (before : List (HeldSegment S K prev)) (fetch : ReadCross) (src : List SourcePacket)
    (core out : List rows_) (time : ℕ) : Prop :=
  let tips := boundaryPackets fetch low high src
  ∃time',BoundaryAction v read low high before tips.ret.1 tips.ret.2 core out time' ∧ time=tips.time+time'

theorem BoundaryAction.of_margin (clean : SiteBand.Fused U low.1 high.1 (SiteBand.fuse raw))
    (model : RoofSite S T U G low.1 high.1) (width : low.1≤high.1)
    (run : MarginRun v read low high before (SiteBand.fuse raw) core out work) :
    ∃t,BoundaryAction v read low high before
      (bandTip false low (SiteBand.fuse raw).head?) (bandTip true high (SiteBand.fuse raw).getLast?)
      core out t ∧ t≤work := by
  cases run with
  | closed _ l r => exact ⟨_,.closed _ l r,by omega⟩
  | left _ l r mem key hit ran =>
    rw [boundary_left clean model width hit]
    exact ⟨_,.left _ l r mem key ran,by omega⟩
  | right _ l r mem key hit ran =>
    rw [boundary_right clean model width hit]
    exact ⟨_,.right _ l r mem key ran,by omega⟩
  | both _ l r ml mr kl kr hl hr one two =>
    rw [boundary_left clean model width hl,boundary_right clean model width hr]
    exact ⟨_,.both _ l r ml mr kl kr one two,by omega⟩
  | joined l r ml mr kl kr gap ran =>
    have only := (clean.only_join gap).2.2
    rw [only]
    exact ⟨_,.joined l r ml mr kl kr ran,by omega⟩

theorem use_boundaries (clean : SiteBand.Fused U low.1 high.1 (SiteBand.fuse raw))
    (model : RoofSite S T U G low.1 high.1) (width : low.1≤high.1)
    (supplies : HaveContacts fetch D encode)
    (run : MarginRun v read low high before (SiteBand.fuse raw) core out work) :
    ∃time,ReadBoundaries v read low high before fetch (raw.map enc) core out time ∧
      time≤work+16*raw.length+265 := by
  obtain ⟨seen,cost⟩ := boundary_packets supplies low high raw
  obtain ⟨t,ran,charged⟩ := BoundaryAction.of_margin clean model width run
  exact ⟨_,⟨t,by rw [seen];exact ran,rfl⟩,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex

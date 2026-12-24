module

public import DCH.Merger.ReverseInterval

public import DCH.Merger.Machine.ReversePacketCore

/-! Consume the phase-I crossing stream in order. Each reverse pair reads
its two endpoints, locates the fresh splitter slice by two ranks and scans
one clipped interval from the saved left incidence. -/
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

variable {arr last : ColumnArray (UpperChain T)} {core : Opposite (K:=K) tab bands}
  {steps search : ℕ}

/-- The two list values stand for the threaded predecessor and
successor handles. Reading a handle does not copy its thread. -/
structure CrossFinger where
  point : Point
  before : List Point
  after : List Point

def CrossFinger.Provides {L : List Point} (z : CrossFinger) (p : Point) (cur : Cursor L p.1) : Prop :=
  z.point=p ∧ cur.before=z.before ∧ cur.after=z.after

abbrev ReadCross := PhaseRef → TimeM ℕ (Option CrossFinger)

def ReadCross.Supplies (fetch : ReadCross) (L : List Point) (x : PhaseRef) (p : Point) : Prop :=
  (∃z,(fetch x).ret=some z ∧ ∃cur : Cursor L p.1,z.Provides p cur) ∧ (fetch x).time≤128

def ReadyPairs (fetch : ReadCross) (L : List Point) (encode : End → PhaseRef) (bs : List Bnd) :=
  ∀e f,SiteBand.reversed (.equality e) (.equality f)∈bs →
    fetch.Supplies L (encode (.equality e)) e.point ∧ fetch.Supplies L (encode (.equality f)) f.point

inductive ProcessCore (K : Finset Shortcut) (S : Finset Point) (tab : CandidateTable T) (fetch : ReadCross) :
    A → List SourcePacket → A → List (HeldSegment S K tab) → ℕ → Prop
  | done (a : A) : ProcessCore K S tab fetch a [] a [] 1
  | forward (l r : PhaseRef) (more : ProcessCore K S tab fetch a ps b out time) :
    ProcessCore K S tab fetch a (.forward l r::ps) b out (time+4)
  | reverse (l r : PhaseRef) (a : A) (x y : CrossFinger)
      (left : (fetch l).ret=some x) (right : (fetch r).ret=some y)
      (cur : Cursor (UpperChain (discretize S K)) x.point.1) (prev : cur.before=x.before) (next : cur.after=x.after)
      (segment : HeldSegment S K tab)
      (run : RefineSegment tab x.point y.point (tab.interval a x.point y.point).handle cur segment used)
      (more : ProcessCore K S tab fetch (tab.interval a x.point y.point).rest ps b out time) :
    ProcessCore K S tab fetch a (.reverse (some l) (some r)::ps) b (segment::out)
      ((fetch l).time+(fetch r).time+(tab.interval a x.point y.point).work+used+time+20)

variable {fetch : ReadCross}

theorem ReadyPairs.tail {b : Bnd} (ok : ReadyPairs fetch D encode (b::bands)) : ReadyPairs fetch D encode bands :=
  fun e f m => ok e f (.tail _ m)

theorem process_core (log : SecondTrace W tab arr core last search steps) (ok : ReadyPairs fetch D encode bands) :
    ∃time,ProcessCore K S tab fetch arr (bands.map enc) last core.blocks time ∧
      time≤34*(search+steps)+18*(bands.map (SiteBand.reverseColumns D)).sum+380*bands.length+1 := by
  induction log with
  | done a => exact ⟨_,.done _,by simp⟩
  | forward p q more ih =>
    obtain ⟨time,run,paid⟩ := ih ok.tail
    refine ⟨_,.forward (encode p) (encode q) run,?_⟩
    simp only [List.map_cons,List.sum_cons,SiteBand.reverseColumns,List.length_cons]
    omega
  | backward a e f g h left right width lo hi bs es logged ordered built cells saved more ih =>
    obtain ⟨time,run,paid⟩ := ih ok.tail
    obtain ⟨⟨⟨⟨px,xb,xa⟩,found,cur,same,before,after_⟩,lc⟩,⟨⟨⟨py,yb,ya⟩,seen,_,same',_⟩,rc⟩⟩ :=
      ok e f List.mem_cons_self
    change px=e.point at same
    change py=f.point at same'
    subst px py
    obtain ⟨spent,segment,bill⟩ := refine_segment cur left right width ordered built saved
    refine ⟨_,.reverse _ _ _ _ _ found seen cur before after_ _ segment run,?_⟩
    simp only [List.map_cons,List.sum_cons,SiteBand.reverseColumns,List.length_cons,ReverseEnd.column]
    omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex

module

public import DCH.Merger.SourceFaceFirst
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationSeekNear
public import DCH.Merger.Machine.SourceTripleRead
public import DCH.Merger.Machine.ReplaceChooseGuard
import Mathlib.Tactic

/-! Bounded entry reads from the saved equality registers and the source shells. Each pin is a single outgoing station address on the actual clipped row. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set ClipAccess WorkingGuard
variable {x₀ x₁ mid : ℝ} {low high : Word} {pins : Point → ℕ}
  {ps : List Point} {u m w : Cell} {src : List Cell} {l r' : Point}

def Pinned (site : Sites tab a b) (n : Names) (pins : Point → ℕ) :=
  ∀z∈ClippedChain T G,z.1∈Icc a.point.1 b.point.1 → z.1∈forwardZone S T G →
    ∃e,site.Landing z.1 e ∧ pins z=n.atSite e

structure Guide where
  names : Names
  book : StationStore
  exits : Exits
  pins : Point → ℕ
  contacts : SourceFace.Slots

structure Guide.Valid (guide : Guide) (site : Sites tab a b) (src : List Cell) (nameAt : End → ℕ) : Prop where
  names : guide.names.atSite=nameAt
  line : StationLine guide.book guide.names.atSite guide.names.port site
  labels : guide.exits.Valid guide.names site
  pinned : Pinned site guide.names guide.pins
  index : PortIndex src T G guide.contacts

def anchor (pins : Point → ℕ) (ps : List Point) (low high : Word) : TimeM ℕ ℕ := do
  TimeM.tick 12
  match low,high with
  | .ptr k,_ => return k
  | _,.ptr k => return k
  | _,_ =>
    let z ← SourceFace.earliest ps
    return (z.map pins).getD 0

def outward (book : StationStore) (data : Exits) (g : Bool) (h : ℝ) (saved : Word)
    (i : ℕ) : TimeM ℕ Word := do
  TimeM.tick 4
  match saved with
  | .ptr k => return .ptr k
  | _ =>
    let ans ← seek book data g h 25 i
    return BridgeCode.name ans

def Guide.read (guide : Guide) (u m w : Cell) (low high : Word) : TimeM ℕ (Word × Word) := do
  TimeM.tick 112
  let k ← anchor guide.pins (readThree guide.contacts u m w) low high
  let x ← outward guide.book guide.exits false u.point.1 low k
  let y ← outward guide.book guide.exits true w.point.1 high k
  return (x,y)

theorem anchor_cost (short : ps.length≤6) :
    (anchor pins ps low high).time≤61 := by
  unfold anchor
  simp only [TimeM.time_bind,TimeM.time_tick]
  split <;> simp only [TimeM.time_pure,TimeM.time_bind,SourceFace.earliest_time] <;> omega

theorem outward_cost (g : Bool) (h : ℝ) (saved : Word) (i : ℕ) :
    (outward book data g h saved i).time≤305 := by
  have bill := seek_time book data g h 25 i
  unfold outward
  simp only [TimeM.time_bind,TimeM.time_tick]
  split <;> simp only [TimeM.time_pure,TimeM.time_bind] <;> omega

theorem Guide.read_cost (guide : Guide) (u m w : Cell) (low high : Word) :
    (guide.read u m w low high).time≤783 := by
  let init := anchor guide.pins (readThree guide.contacts u m w) low high
  have initial : init.time≤61 := anchor_cost (read_size ..)
  have first_ := outward_cost (book:=guide.book) (data:=guide.exits) false u.point.1 low init.ret
  have last_ := outward_cost (book:=guide.book) (data:=guide.exits) true w.point.1 high init.ret
  simp only [Guide.read,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  unfold init at *
  omega

end Stations

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceCabinetRead

/-! Operational witnesses and result projection for the clipped-contact branch of Replace. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

variable {newFront newPorts : SourceFace.Slots}

namespace Cabinet
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

/-- Choices of storage, phase trace, strips and station patches for one call.
The result uses the returned heap, tapes, ports, station store and guide. -/
structure Trace (f : Cabinet I d S) (p : Point) (L : List Point) where
  view : View
  opened : Opened f.image (f.slab view) p L
  repair : RepairTrace opened
  after_ : SourceImage (I.replace d p L)
  tags : Point → EdgeNames
  sweep : Sweep
  N : Finset Shortcut
  arc : IndexedArchive f.table opened.next N
  store : CutStore
  labels : Point → EdgeNames
  fixed : Point → EdgeNames
  call : TimeM ℕ StationStore
  stamp : TimeM ℕ GuideFields

def Trace.main (t : Trace f₀ p L) :=
  t.repair.withShells f₀.arc.edge t.tags f₀.store f₀.fixed t.sweep f₀.ports f₀.front t.call

def Trace.next (t : Trace f₀ p L) : Cabinet (J) d S :=
  ⟨t.after_,f₀.table,t.opened.next,t.N,t.arc,t.store,f₀.start,f₀.selected,t.labels,t.fixed,
    t.main.state.1.1.2,t.main.state.2,f₀.sta,f₀.idx,t.call.ret,t.stamp.ret⟩

def Trace.result (t : Trace f₀ p L) : CallResult (Cabinet (J) d S) :=
  let out := appendWork t.main t.stamp
  ⟨t.next,out.output,out.time,out.peak⟩

structure Trace.Runs (t : Trace f₀ p L) (handle : ℕ) (lo hi : Point) (reuse : Point → Option ℕ)
    (csp : ℕ) : Prop where
  source : (f₀.slab t.view).Resident f₀.image
  rows : RowViews S f₀.K t.view.thread
  decoded : t.repair.LocalInput f₀.front f₀.arc.edge
  forward : t.repair.ForwardStep t.after_ f₀.arc.edge t.tags handle lo hi reuse csp
  reverse : t.repair.ReverseStep f₀.store f₀.fixed t.sweep t.N
  joined : t.repair.BothConnected f₀.arc.edge t.tags f₀.store f₀.fixed t.sweep t.arc t.store
  edges : t.repair.TapeWrites f₀.arc.edge t.tags f₀.store f₀.fixed t.sweep t.arc t.labels t.fixed
  stations : t.repair.StationWrites f₀.idx t.arc t.call
  pins : t.repair.PinWrites f₀.arc.edge t.tags f₀.idx f₀.data t.call t.stamp

inductive Executes (I : Inputs) (d : Bool) (p : Point) (L : List Point) (handle : ℕ)
    (lo hi : Point) (reuse : Point → Option ℕ) (csp : ℕ) :
    {X : Finset Point} → Cabinet I d X → CallResult (Cabinet (I.replace d p L) d X) → Prop where
  | contact {f : Cabinet I d (I.side (!d)).toFinset} (t : Trace f p L)
      (runs : t.Runs handle lo hi reuse csp) : Executes I d p L handle lo hi reuse csp f t.result

structure Returned (f : Cabinet I d X) (p : Point) (L : List Point) (csp : ℕ)
    (out : CallResult (Cabinet (J) d X)) : Prop where
  valid : out.state.Valid
  read : out.state.locators.Valid (J)
  report : out.output=(I.report (J)).map out.state.locateAt
  preserved : ∀q∈I.points,q∈(J).points → out.state.locateAt q=f.locateAt q
  work : out.time+out.state.phi csp≤f.phi csp+guardConstant csp*(1+L.length+out.output.length)
  peak : out.peak≤f.image.heap.keys.card+guardPeak csp*(1+I.left.length+I.right.length+L.length)
  volume : out.state.arc.volume≤12*((J).left.length+(J).right.length)

end Cabinet

end DCH.Merger.Physical.PaperReplace

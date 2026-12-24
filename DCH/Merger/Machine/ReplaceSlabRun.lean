module

public import DCH.Merger.Machine.ReplaceOpenSlab

/-! The execution of one interior edit, including the marshalled source call, both certificate passes, queue publication and locator return. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}

def prefixAllowance (d : Bool) (n : ℕ) := openTime d n+18+(22*n+56)+(21*n+73)
def prefixScale := openScale+147
def slabScale := dualScale (prefixScale+1164)
def slabConstant (csp : ℕ) := dualConstant csp slabScale
def slabPeak (csp : ℕ) := prefixScale+5+interiorScale csp

theorem prefix_paid (d : Bool) (n : ℕ) : prefixAllowance d n≤prefixScale*(1+n) := by
  unfold prefixAllowance prefixScale
  rw [Nat.add_mul]
  have := open_time d n
  omega

def Slab.potential (u : Slab I d) (csp : ℕ) :=
  dualPotential I d u.whole.selected (u.rev.selections.image PointCertificate.origin)
    u.whole.energy u.rev.energy csp slabScale

structure RepairSlice (x : Opened s u p L) where
  i : SiteEnd S V u.G
  j : SiteEnd S V u.G
  part : u.whole.Local i j
  a : SiteEnd S T u.G
  b : SiteEnd S T u.G
  forward : Sites u.table a b
  reverse : Opposite (K:=u.K) x.next forward.bands
  n : ℕ
  edit : ArchivePatch part forward n

abbrev Opened.Clip (x : Opened s u p L) := ClipEntry x.post x.v u.G u.marks u.labels x.finger

structure ExecutionBundle (Slice Clip Block Result : Type) where
  slice : Slice
  entry : ℕ
  effort : ℕ
  built : List Block
  clip : Clip
  res : Result
  loc : LocatorTable
  proposals : Point → Proposal

abbrev RepairTrace (x : Opened s u p L) :=
  ExecutionBundle (RepairSlice x) x.Clip (HeldSegment S u.K x.next) (CallResult (StreamState d))

variable {x : Opened s u p L}

def RepairTrace.prefix (r : RepairTrace x) :=
  openTime d L.length+18+(22*L.length+56)+extentWork u.get r.clip.clip.at_ L

def RepairTrace.out (r : RepairTrace x) :=
  chargePass (openPeak s.heap L.length) r.prefix r.res

def RepairTrace.potential (r : RepairTrace x) (csp : ℕ) :=
  dualPotential (J) d r.slice.forward.selected (r.slice.reverse.selections.image PointCertificate.origin)
    r.slice.forward.energy r.slice.reverse.energy csp slabScale

structure RepairTrace.Runs (r : RepairTrace x) (handle : ℕ) (lo hi : Point)
    (reuse : Point→Option ℕ) : Prop where
  init : x.Reads handle lo hi reuse
  refresh : ExtentsReady u.ranges u.get r.clip
  passes : ∃(k : Mem) (array : ColumnArray (UpperChain (discretize T u.G))) (tail : CallResult (StreamState d)),
    StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j array ∧
    dualRun u.book u.ids k lo hi u.sta r.clip.renew.out.tape u.base u.valid r.slice.part.live array
      u.K x.next u.aux (x.post.valid.packetArray x.back) x.post.view u.rev.blocks (u.aux.guard u.faces)
      r.built x.t x.v d tail
      (Emission r.slice.edit d u.selected u.owners u.faces r.proposals) ∧
    r.res=chargePass x.v.size
      (beginWork (r.clip.clip.cursor.collect r.slice.i.point.1 r.slice.j.point.1) L.length r.clip.work) tail

structure RepairTrace.Checked (r : RepairTrace x) (lo hi : Point) (csp : ℕ) : Prop where
  start : x.Checked lo hi
  fringe : Nonempty (FringeInput r.slice.part u.rev x.post.view lo hi T)
  bracket : r.slice.edit.low.point.1<lo.1 ∧ hi.1<r.slice.edit.high.point.1
  bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) r.slice.edit u.rev r.slice.reverse r.entry r.effort csp
  second : ∃array,∃stream : PhaseStream r.slice.edit array r.effort,
    stream.Second x.post.view u.rev (x.post.valid.packetArray x.back) r.slice.reverse ∧
    VisitedSecond stream x.post.view u.rev (x.post.valid.packetArray x.back) x.next (u.aux.guard u.faces)
      (u.aux.reader x.v.heap d) r.built r.slice.reverse.blocks
  sub : r.built <:+: r.slice.reverse.blocks
  main : RepairResult r.proposals (interiorRun
      (Emission r.slice.edit d u.selected u.owners u.faces r.proposals) x.post x.v u.search u.marks u.labels x.finger u.book u.ids u.nameAt u.sta
      u.base u.valid x.back x.next u.aux u.faces lo hi r.slice.part u.rev r.built)
    (interiorScratch I d r.entry r.effort L.length) r.slice.edit x.post x.v u.start u.rows u.selected u.owners u.faces x.room s.dir s.addr r.res r.loc
  space : ArchiveSpace.volume r.slice.forward r.slice.reverse≤12*((J).left.length+(J).right.length)

end DCH.Merger.Physical.PaperReplace

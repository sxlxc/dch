module

public import DCH.Merger.Machine.ReplaceBlankBudget

/-! Trace for a blank patch. The branch test reads the post-splice registers and uses the three saved shells. The bridge program reads empty finite lists and still repairs the affected support edges. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

variable {store : CutStore} {fixed tags : Point → EdgeNames} {idx : Seeds} {data : GuideFields}
  {img : SourceImage (I.replace d p L)}
local notation "before_" => IndexedArchive.Guarded (d:=d) (Slab.archive u edge) store s (Slab.start u)
  (Slab.selected u) tags fixed ports front (Slab.sta u) idx (Slab.book u) data
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "Home" edit:max => Housed img d (SourceFace.Blank.sites edit (Slab.whole u))
  (Slab.start u) (Slab.rows u) (Slab.selected u) (Slab.owners u) (Slab.faces u)

namespace Cabinet
variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

def heapOnly (d : Bool) (res : CallResult (BlankState d)) : CallResult Storage :=
  ⟨res.state.heap,res.output,res.time,res.peak⟩

structure BlankTrace (f : Cabinet I d S) (p : Point) (L : List Point) (lo hi : Point) where
  view : View
  opened : Opened f.image (f.slab view) p L
  edit : SourceFace.Blank opened.post.view (I.side d).toFinset ((I.replace d p L).side d).toFinset
    f.arc.G f.arc.ranges lo hi
  reverse : Opposite (K:=f.K) opened.next (edit.sites f.arc.forward).bands
  call : CallResult Storage
  image : SourceImage (I.replace d p L)

def BlankTrace.next (t : BlankTrace f₀ p L lo hi) : Cabinet (J) d S :=
  ⟨t.image,f₀.table,t.opened.next,f₀.K,t.opened.blankArchive f₀.arc.edge t.edit t.reverse,
    f₀.store,f₀.start,f₀.selected,f₀.tags,f₀.fixed,f₀.ports,(t.opened.clearBlank f₀.front).ret,
    f₀.sta,f₀.idx,f₀.book,f₀.data⟩

def blankExtra (x : Opened s u p L) (front : SourceFace.Slots) (edge : Fields) :=
  (x.localRead front edge).time+1+(22*L.length+56)+(SourceFace.Blank.mark L).2+(x.clearBlank front).time

def BlankTrace.result (t : BlankTrace f₀ p L lo hi) : CallResult (Cabinet (J) d S) :=
  let extra := blankExtra t.opened f₀.front f₀.arc.edge
  ⟨t.next,t.call.output,t.call.time+extra,t.call.peak+extra⟩

structure BlankTrace.Runs (t : BlankTrace f₀ p L lo hi) (handle : ℕ) (reuse : Point → Option ℕ) : Prop where
  source : (f₀.slab t.view).Resident f₀.image
  splice : SourceRun f₀.image.heap d handle L reuse t.opened.t t.opened.v
  left : t.opened.v.reg 7=.ptr t.opened.leftCell.addr
  right : t.opened.v.reg 8=.ptr t.opened.rightCell.addr
  empty : (t.opened.localRead f₀.front f₀.arc.edge).ret=none
  change : CandidateWindow.Edit f₀.other t.opened.post.view lo hi t.opened.next (22*L.length+56)
  bits : ∃g∈f₀.arc.ranges,∀e∈(SourceFace.Blank.mark L).1,
    e.2=true ∧ (MarkedVertex.mk e.1 (some g.cut)).Valid f₀.arc.G
  renewed : t.edit.SameBack f₀.arc.reverse t.reverse
  bridge : ∃res,blankExec f₀.image.heap d handle L reuse res ∧ t.call=heapOnly d res
  after_ : Preserved t.opened.post t.opened.v t.opened.room f₀.image.dir f₀.image.addr
    (publicEvent f₀.arc.owners) t.call.state t.image.es t.image.addr
  heap : t.image.heap=t.call.state
  directory : t.image.root=f₀.image.root ∧ t.image.l=f₀.image.l ∧ t.image.r=f₀.image.r ∧
    t.image.dir=f₀.image.dir ∧ t.image.room=t.opened.room
  chains : t.image.A=t.opened.post.chain false ∧ t.image.B=t.opened.post.chain true
  stored : t.opened.v.size≤f₀.image.heap.keys.card+5*L.length+(bankIds t.opened.post.bank).length
  balance : t.image.heap.keys.card+I.eventSet.card+5+(bankIds t.opened.post.bank).length=
    t.opened.v.size+(I.replace d p L).eventSet.card

theorem blank_overhead (decode : (x.localRead front edge).time≤624)
    (clear : (x.clearBlank front).time=8*L.length+9) :
    blankExtra x front edge≤33*L.length+691 := by
  unfold blankExtra
  rw [clear,(SourceFace.Blank.mark_spec _).2]
  omega

end Cabinet

end DCH.Merger.Physical.PaperReplace

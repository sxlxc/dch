module

public import DCH.Merger.Machine.ReplaceTableSpace
public import DCH.Merger.Machine.ReplaceTurnReturn

/-! A represented depot augmented by the interleaved search list. The result includes the returned base state and the updated list, with an explicit allocation and traversal charge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


structure Model (I : Inputs) (d : Bool) (X : Finset Point) where
  base : Depot I d X
  spine : ReversePatch.Links.Store
  pins : Spine.PinTables
  markers : Spine.Markers
  cache : Spine.Cache

namespace Model
variable {s : Model I d X}

structure Valid (s : Model I d X) : Prop where
  base : s.base.Valid
  boundaries : reversible s.base.cabinet
  held : s.base.cabinet.arc.threaded s.spine
  attached : s.base.cabinet.arc.anchored s.pins
  labelled : s.base.cabinet.arc.labelled s.markers
  cached : s.base.cabinet.arc.cached d s.spine s.cache

def loc (s : Model I d X) := s.base.loc
def phi (s : Model I d X) (csp : ℕ) := 9000*(s.base.phi csp+credit s.base.cabinet csp)
/-- The five per-interval positions count a linked record, a marker,
a side bit and both edge records. The header has its own fields.
Each source vertex receives two contact positions. -/
def size (s : Model I d X) := s.base.space+5*s.base.cabinet.arc.threadSize+Threaded.fields s.base.cabinet+2*(I.left.length+I.right.length)+9

def pack (s : Model I d X) (b : CallResult (Depot Y d X)) (h : ReversePatch.Links.Store)
    (now : Spine.PinTables) (next : Spine.Markers) (fresh : Spine.Cache) (t : ℕ) :
    CallResult (Model Y d X) :=
  ⟨⟨b.state,h,now,next,fresh⟩,b.output,b.time+t,b.peak+5*s.base.cabinet.arc.threadSize+Threaded.fields s.base.cabinet+2*(I.left.length+I.right.length)+9+t⟩

def Run (s : Model I d X) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    (csp : ℕ) (ret : CallResult (Model Y d X)) :=
  ∃b h now next fresh t,Both I d handle L reuse csp s.spine s.pins s.markers s.cache s.base b h now next fresh t ∧ ret=s.pack b h now next fresh t

def fee (csp : ℕ) := 9000*Reclaim.rate csp+9000*Threaded.rate csp+6700000
def scratch (csp : ℕ) := 9000*Reclaim.extraPeak csp+9000*Threaded.peak csp+6700000

structure Post (s : Model I d X) (L : List Point) (csp : ℕ)
    (ret : CallResult (Model Y d X)) : Prop where
  valid : ret.state.Valid
  read : ret.state.loc.Valid Y
  report : ret.output=(I.report Y).map ret.state.loc.locate
  preserved : ∀q∈I.points,q∈Y.points → ret.state.loc.locate q=s.loc.locate q
  work : ret.time+ret.state.phi csp≤s.phi csp+fee csp*(1+L.length+ret.output.length)
  peak : ret.peak≤scratch csp*(1+I.left.length+I.right.length+L.length)
  live : ret.state.size≤96*(1+Y.left.length+Y.right.length)
  volume : ret.state.base.cabinet.arc.volume≤12*(Y.left.length+Y.right.length)
  other : ∃v : Other ret.state.base, v.Resident ∧ Spine.Resident ret.state.spine v.forward v.reverse ∧
      Spine.Anchored v.forward v.reverse ret.state.pins.exchange ∧
      Spine.Cached (!d) ret.state.spine ret.state.cache.turn v.forward v.reverse

theorem Valid.live (ok : s.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    s.size≤96*(1+I.left.length+I.right.length) := by
  have heap : s.base.space≤22*(1+I.left.length+I.right.length) :=
    ok.base.fit.linear ok.base.valid gp ex
  have records := Threaded.live ok.base.valid gp ex
  have tables := fields_bound ok.base.valid
  unfold size
  omega

theorem post (base : BothViews s.base L csp b)
    {now : Spine.PinTables} {next : Spine.Markers} {fresh : Spine.Cache}
    (done : Posted s.base.cabinet L csp b h now next fresh time)
    (space : s.size≤96*(1+I.left.length+I.right.length)) :
    Post s L csp (s.pack b h now next fresh time) := by
  obtain ⟨cache,labels,_,⟨tables,used,paid,charge,scratch_⟩,cost_,heap_⟩ := done
  obtain ⟨v,stored,_⟩ := base.other
  have shared : Spine.Resident h v.forward v.reverse :=
    Spine.Resident.turn paid.ok (show Exchange.Reoriented _ _ _ _ from stored).toSwapped
  have turned : Spine.Anchored v.forward v.reverse now.exchange :=
    Spine.Anchored.exchange tables stored.toSwapped stored.low stored.high
  refine ⟨⟨base.valid,base.boundaries,paid.ok,tables,labels,cache⟩,base.read,base.report,base.preserved,
    ?_,?_,?_,base.volume,v,stored,shared,turned,
    Spine.Cached.flip cache base.certificate stored⟩
  · have main := base.work
    have xtra := paid.cost.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left (Threaded.rate csp) (Nat.le_add_right _ b.output.length)) _)
    simp only [pack,phi,fee,Nat.add_mul,Nat.mul_assoc]
    omega
  · have a := base.peak
    have z := paid.space
    unfold size at space
    simp only [pack,scratch,Nat.add_mul,Nat.mul_assoc]
    omega
  · have cap := base.live
    have cells : b.state.cabinet.arc.threadSize≤12*(Y.left.length+Y.right.length) :=
      (ReversePatch.count_le _ _).trans base.volume
    have attachments := fields_bound base.valid.valid
    simp only [pack,size]
    omega

end Model

end Threaded

end DCH.Merger.Physical.PaperReplace

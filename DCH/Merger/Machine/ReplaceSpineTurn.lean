module

public import DCH.Merger.Machine.ReplaceThreadCreate
public import DCH.Merger.Machine.ReplaceTurnPhysical

/-! Changing side reuses every link and handle. The existing reference change of direction still pays to recreate the private directory. -/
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
open ReversePatch
namespace Threaded
namespace Model
variable {X : Finset Point} {s : Model I d X} {csp : ℕ}

theorem exchange {v : Other s.base} (ok : s.Valid) (resident : v.Resident) (csp : ℕ) :
    Spine.Resident s.spine v.forward v.reverse ∧
    Spine.Anchored v.forward v.reverse s.pins.exchange ∧
    Spine.Cached (!d) s.spine s.cache.turn v.forward v.reverse ∧
    Spine.credit v.forward v.reverse+22368*(214*v.reserve csp)≤credit s.base.cabinet csp := by
  have p := exchange_ready ok.base.valid ok.boundaries
  unfold Other.Resident at resident
  refine ⟨Spine.Resident.turn ok.held resident.toSwapped,
    Spine.Anchored.exchange ok.attached resident.toSwapped resident.low resident.high,
    Spine.Cached.flip ok.cached p resident,?_⟩
  have z : v.reserve csp≤s.base.cabinet.arc.reserve csp := resident.paid p csp
  rw [credit,IndexedArchive.threadCredit,Spine.credit_turn resident.toSwapped]
  omega

def turnResult (s : Model I d X) (b : CallResult (Startup.Initial I (!d)))
    (ids : Spine.Markers) (ticks : ℕ) :
    CallResult (Initial I (!d)) :=
  ⟨⟨b.state,s.spine,s.pins.exchange,ids,s.cache.turn⟩,b.output,b.time+4+ticks,
    b.peak+5*s.base.cabinet.arc.threadSize+Threaded.fields s.base.cabinet+2*(I.left.length+I.right.length)+9+4+ticks⟩

def Turn (s : Model I d X) (r : CallResult (Initial I (!d))) :=
  ∃(b : Switch.Panel I (!d)) (v : Switch.Panel.Directory b),∃t ids ticks,
    Switch.Activate I d s.base b ∧ v.Runs ∧
    Switch.AtSource v.heap (b.base.source (!(!d))) t ∧
    Startup.Catalog.Fill s.spine v.data.heap v.data.crossings ids ticks ∧
    r=turnResult s (Switch.distance s.base v t) ids ticks

theorem carry {b : CallResult (Startup.Initial I (!d))} (ok : s.Valid)
    (run : Switch.Run s.base b) (csp : ℕ) :
    b.state.cabinet.arc.threaded s.spine ∧ b.state.cabinet.arc.anchored s.pins.exchange ∧
    b.state.cabinet.arc.cached (!d) s.spine s.cache.turn ∧
    credit b.state.cabinet csp≤credit s.base.cabinet csp := by
  cases s with
  | mk w links pins ids cache =>
    cases run with
    | swap step v _ _ =>
      cases step with
      | turn w other stored =>
        have transfer := exchange (v:=other) ok stored csp
        cases d <;> exact transfer

structure Turned (s : Model I d X) (r : CallResult (Initial I (!d))) : Prop where
  ready : r.state.Valid
  same : r.state.loc.locate=s.loc.locate
  pointers : r.state.spine=s.spine
  samePins : r.state.pins=s.pins.exchange
  sameCache : r.state.cache=s.cache.turn
  credit : ∀csp,r.state.phi csp≤s.phi csp
  work : r.time≤(Switch.rate+484)*(1+I.left.length+I.right.length)
  peak : r.peak≤(96+(Switch.rate+484))*(1+I.left.length+I.right.length)

theorem turn (ok : s.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃r,Turn s r ∧ Turned s r := by
  obtain ⟨b,run,post⟩ := Switch.turn ok.base ok.boundaries gp ex
  obtain ⟨a,v,cursor,step,write,read_,valid,rfl⟩ := post.directory
  obtain ⟨ids,ticks,filled,labels,charge⟩ :=
    valid.table.fill valid.covers (carry ok run 125).1 post.ready post.volume
  refine ⟨turnResult s (Switch.distance s.base v cursor) ids ticks,
    ⟨a,v,cursor,ids,ticks,step,write,read_,filled,rfl⟩,
    ⟨post.valid,post.ready,(carry ok run 125).1,(carry ok run 125).2.1,labels,(carry ok run 125).2.2.1⟩,
    post.same,rfl,rfl,rfl,fun c => Nat.mul_le_mul_left 9000 (Nat.add_le_add (post.credit c) (carry ok run c).2.2.2),?_,?_⟩
  · have t := post.work
    simp only [turnResult,Nat.add_mul]
    omega
  have prior := post.peak
  have attachments := fields_bound ok.base.valid
  have records := Threaded.live ok.base.valid gp ex
  simp only [turnResult,Nat.add_mul] at prior ⊢
  omega

end Model
end Threaded

end DCH.Merger.Physical.PaperReplace

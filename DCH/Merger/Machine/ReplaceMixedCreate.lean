module

public import DCH.Merger.Machine.ReplaceMixedEntry

/-! Charge the boundary adapter and the linked search list in the same creation run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Seeding Rim Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Extended
variable {f : Rim.Frame} {R X : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

namespace Mixed
open Threaded (Model)

abbrev Home (f : Rim.Frame) (I : Inputs) (d : Bool) := Model.Initial (f.pad I) d

def publish (f : Rim.Frame) (I : Inputs) (d : Bool) (raw : CallResult (Home f I d)) :
    CallResult (Home f I d) :=
  let fee := (Adapter.enter f I).time+(Adapter.trim raw.output).time
  ⟨raw.state,(Adapter.trim raw.output).ret,raw.time+fee,raw.peak+raw.state.size+fee⟩

def Create (f : Rim.Frame) (I : Inputs) (d : Bool) (out : CallResult (Home f I d)) :=
  (Adapter.enter f I).ret=f.pad I ∧ ∃raw,Model.Create (f.pad I) d raw ∧ out=publish f I d raw

def newRate := Model.createFee 125*9+1000

structure Created (f : Rim.Frame) (I : Inputs) (d : Bool) (out : CallResult (Home f I d)) : Prop where
  valid : out.state.Valid
  locators : out.state.loc.Valid I
  ordered : out.output=I.visible.map out.state.loc.locate
  cost : out.time+out.state.phi 125≤newRate*(1+I.left.length+I.right.length)
  peak : out.peak≤newRate*(1+I.left.length+I.right.length)
  live : out.state.size≤864*(1+I.left.length+I.right.length)
  volume : out.state.base.cabinet.arc.volume≤108*(1+I.left.length+I.right.length)

private theorem combined {k a b t φ p n g j m : ℕ}
    (time : t+φ≤k*(1+a+b)) (peak : p≤k*(1+a+b))
    (held : n≤864*(1+a+b)) (input : g=20*(a+b)+108)
    (output : j=12*m+18) (length : m≤a+b) :
    t+(g+j)+φ≤(k+1000)*(1+a+b) ∧ p+n+(g+j)≤(k+1000)*(1+a+b) := by
  rw [Nat.add_mul]
  constructor <;> omega

theorem created (h : f.Suitable R) (ok : Domain R I) {raw : CallResult (Home f I d)}
    (start : Model.Created (A) d raw) : Created f I d (publish f I d raw) := by
  have output := start.output
  rw [h.visible ok.within] at output
  have trim := Adapter.trim_exact f I.visible raw.state.loc.locate
  rw [←output] at trim
  have bill := (start.cost 125).trans (lift_bound f I _)
  have peak := (start.peak 125).trans (lift_bound f I _)
  have live : raw.state.size≤864*(1+I.left.length+I.right.length) :=
    start.live.trans (lift_bound f I 96)
  have visible := Creation.visible_length I
  have fee := (Adapter.entry f I).2
  obtain ⟨time,space⟩ := combined bill peak live fee trim.2 visible
  refine ⟨start.valid,ok.read h start.read,trim.1,time,space,live,?_⟩
  · have size := start.valid.base.valid.volume (ok.geometry h).1 (ok.geometry h).2
    obtain ⟨a,b⟩ := f.length I
    change raw.state.base.cabinet.arc.volume≤_
    omega

variable (d) in
theorem create (h : f.Suitable R) (ok : Domain R I) :
    ∃out : CallResult (Home f I d), Create f I d out ∧ Created f I d out := by
  obtain ⟨raw,run,post⟩ := Model.create d (h.legal ok.within ok.legal)
    (ok.geometry h).1 (ok.geometry h).2 (h.cover ok.within ok.gp ok.ex d).1
  exact ⟨_,⟨(Adapter.entry f I).1,raw,run,rfl⟩,created h ok post⟩


end Mixed
end Extended

end DCH.Merger.Physical.PaperReplace

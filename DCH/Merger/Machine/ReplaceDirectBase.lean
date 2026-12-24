module

public import DCH.Merger.Machine.ReplaceDirectReceipt

import Mathlib.Tactic

/-! Follow an exposed handle to its input cell. The base address is exactly the address from the source loader on the requested side, even after a change of direction. -/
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


namespace Direct.Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

variable {w : State f} {loc : LocatorTable} {r : CallResult (State f)}
local notation "call_" => Operations.replace (ops f) w d (LocatorTable.locate loc p) L

theorem owner (ex : exclusive I) {g : Bool} (m : p∈I.side d) (n : p∈I.side g) : d=g := by
  cases d <;> cases g <;> first | rfl | exfalso
  · exact Finset.disjoint_left.mp ex (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr n)
  · exact Finset.disjoint_left.mp ex (List.mem_toFinset.mpr n) (List.mem_toFinset.mpr m)

theorem padded (f : Rim.Frame) (m : p∈I.side d) : p∈(f.pad I).side d := by
  cases d
  · exact f.outer.member (f.inner.member m)
  · exact f.hidden.member (f.gate.member m)

def State.base (w : State f) := w.store.bases

def State.link (w : State f) (id : ℕ) :=
  FingerTree.Code.read w.store.source.heap id 0

def State.packet (w : State f) (d : Bool) (L : List Point) :=
  marshalling w.store.source.heap d L (fun _ => none)

theorem base_injective (ok : rep w I loc) {e : Bool} {q : Point}
    (m : p∈I.side d) (n : q∈I.side e) (same : w.base d p=w.base e q) : p=q := by
  obtain ⟨rfl,valid,_⟩ := ok
  exact valid.base_injective (padded f m) (padded f n) same

theorem link (ok : rep w I loc) (ex : exclusive (f.pad I)) (m : p∈I.side d) :
    w.link (loc.locate p)=some (.ptr (w.base d p)) := by
  obtain ⟨rfl,valid,rfl⟩ := ok
  obtain ⟨_,state⟩ := (show w.store.model.Valid from valid).bridge.ready
  have hm := padded f m
  obtain ⟨v,hv,rfl⟩ := state.find hm
  obtain ⟨e,he,_,pt,id⟩ := state.members hv
  obtain ⟨base,hand⟩ := (state.refs e he).1
  obtain ⟨g,q,oc,stored⟩ := hand.owned
  have member : q∈if g then w.store.model.source.B else w.store.model.source.A := by
    rw [←state.side]
    exact List.mem_filterMap.mpr ⟨e,he,oc⟩
  have eq : q.point=v.point := (hand.rows g q oc).1.trans pt.symm
  have src : v.point∈(f.pad w.inputs).side g := by
    have seq : (if g then w.store.model.source.B else w.store.model.source.A).map Cell.point=(f.pad w.inputs).side g :=
      by cases g <;> first | exact state.left | exact state.right
    rw [←seq,←eq]; exact List.mem_map_of_mem member
  have side := owner ex hm src
  subst g
  have address : w.base d v.point=base := eq ▸ (state.base_id member).trans stored
  change FingerTree.Code.read w.store.model.source.heap
    (locate w.store.model.source.es v.point) 0=some (.ptr (w.base d v.point))
  rw [id,address]
  exact hand.primary

theorem receipt (h : f.Suitable R) (ok : rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) (gone : p∉L) (run : call_ r) :
    w.base.update r.state.base I d p (w.packet d L) := by
  obtain ⟨rfl,ready,rfl⟩ := ok
  obtain ⟨Y,raw,trace,rfl⟩ := run
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  rw [←step] at geo
  have base := Direct.Replace.receipt trace ready (h.edit old.within new_.within legal)
    (old.geometry h).1 geo.1 (old.geometry h).2 geo.2 gone
  exact ⟨fun g q m ne => base.1 g q (padded f m) ne,base.2⟩

end Direct.Bordered

end DCH.Merger.Physical.PaperReplace

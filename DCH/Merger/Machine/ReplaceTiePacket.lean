module

public import DCH.Merger.Machine.ReplaceTieStart
public import DCH.Merger.Machine.ReplacePublicCreate

import Mathlib.Tactic

/-! Stamp new cells by following the input packet before its links are consumed. The allocation log is used only in the proof relating these reads to the surviving bases. -/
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


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

def stampPacket (w : Bordered.State f) (d : Bool) (old : Labels) (L : List Point)
    (ms : List Tie.Mark) : TimeM ℕ Labels := do
  let packet ← Metered.marshal (interface (sourceEntry d)) (sourceState w.store.source.heap d)
    (fun _ => none) L
  stamp packet.state.heap old packet.head ms

theorem loaded (h : Storage) (d : Bool) (L : List Point) :
    let packet := (interface (sourceEntry d)).marshalUsing (sourceState h d) (fun _ => none) L
    ∃xs : List Cell,Chain packet.state.heap 1 xs ∧ head xs=packet.head ∧ xs.map Cell.point=L ∧
      xs.map (fun q => (q.point,q.base))=marshalling h d L (fun _ => none) := by
  let s : Creation.program.machine.State := ⟨Creation.program.createLabel,fun _ => .nil,h⟩
  obtain ⟨xs,data⟩ := decode_packet (code:=createCode) (entry:=createStart)
    s (fun _ => none) L (by simp)
  obtain ⟨heap,first,ids⟩ := marshal_wide (sourceEntry d) s (sourceState h d) rfl (fun _ => none) L
  exact ⟨xs,heap ▸ data.chain,data.head_eq.trans first,data.values,data.bases.trans ids⟩

theorem stampPacket_spec (old : Labels) (d : Bool) (w z : Bordered.State f)
    (rows : L=ms.map C.send) (take : ∀q i,(q,i)∈w.packet d L → z.base d q=i) :
    (stampPacket w d old L ms).ret=write old (address C z d) ms ∧
    (stampPacket w d old L ms).time≤31*ms.length+3 := by
  obtain ⟨xs,chain,first,points,ids⟩ := loaded w.store.source.heap d L
  have bases : xs.map Cell.base=ms.map (address C z d) := by
    have same : xs.map Cell.base=xs.map (z.base d ∘ Cell.point) := by
      apply List.map_congr_left
      intro c mc
      exact (take _ _ (show (c.point,c.base)∈marshalling _ _ _ _ from
        ids ▸ List.mem_map_of_mem mc)).symm
    rw [same,←List.map_map,points,rows,List.map_map]
    rfl
  have run := stamp_fields (old:=old) (ys:=[]) (by rw [List.append_nil];exact chain) bases
  rw [List.append_nil,first] at run
  have meter := Metered.marshal_spec (interface (sourceEntry d)) (sourceState w.store.source.heap d)
    (fun _ => none) L
  simp only [stampPacket,TimeM.ret_bind,TimeM.time_bind,meter.1,run.1,run.2]
  have size := congrArg List.length rows
  rw [List.length_map] at size
  exact ⟨trivial,by omega⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceStartFinish

/-! Initialize the field table read by reclamation. Each public
crossing appears once, so the copy has no conflicting writes and no
other address is initialized. The empty old index retires no records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

def Record.change (r : Record) : Reclaim.Change :=
  (r.event.id,some (r.owner,r.face))

def initFields (rs : List Record) : TimeM ℕ Reclaim.FieldsAt := do
  TimeM.tick (12*rs.length+1)
  let out ← Reclaim.sweep (fun _ => none) (rs.map Record.change)
  pure out.1

theorem fields_spec (rs : List Record) :
    (initFields rs).ret=Reclaim.refresh (fun _ => none) (rs.map Record.change) ∧
    (initFields rs).time=44*rs.length+2 := by
  simp only [initFields,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,
    TimeM.time_tick,(Reclaim.sweep_spec ..).1,(Reclaim.sweep_spec ..).2,List.length_map]
  exact ⟨trivial,by omega⟩

theorem Records.indexed (data : Records u I addr rs) (a : base_) (d : Bool) :
    Reclaim.Indexed I (ownerMap rs) (faceMap rs d) (initFields rs).ret := by
  rw [(fields_spec _).1]
  constructor
  · intro x mx
    obtain ⟨r,mr,rfl⟩ := data.find mx
    unfold Reclaim.bundle
    rw [data.pair mr,data.face mr]
    apply Reclaim.refresh_hit
    · exact List.mem_map_of_mem (f:=Record.change) mr
    · intro w m eq
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      have e : r.event.id=v.event.id := eq
      have same : r=v := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ data.once)).mp
        (data.distinct a) r mr v mv e
      rw [same]
      rfl
  · intro i hi
    by_cases seen : ∃r∈rs,i=r.event.id
    · obtain ⟨r,mr,rfl⟩ := seen
      exact ⟨r.point,data.marked mr,by rw [data.pair mr];rfl⟩
    · exfalso
      apply hi
      apply Reclaim.refresh_kept
      intro w m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      exact fun eq => seen ⟨v,mv,eq⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace

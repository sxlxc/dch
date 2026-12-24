module

public import DCH.Merger.Machine.ReplaceStartReclaim

/-! Concrete setup before the static site passes. The reclamation
fields are copied while the record addresses are available. Both
ordered tapes survive through directory creation. -/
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

variable {fs : List (Point × ℕ)} {xs : List Cell}

structure Tables where
  heap : Storage
  crossings : List Record
  fixed : List (Point × ℕ)
  fields : Reclaim.FieldsAt

def setup (u : Layout) (d : Bool) (h : Storage) (cs : List Crossing) : TimeM ℕ Tables := do
  let active ← owners d h cs
  let guards ← fixed active.1 (u.source (!d))
  let registry ← initFields active.2
  TimeM.tick 6
  pure ⟨guards.1,active.2,guards.2,registry⟩

structure SetUp (u : Layout) (I : Inputs) (d : Bool) (dir : ℕ) (addr : Tagged→ℕ)
    (h : Storage) (cs : List Crossing) (v : Tables) : Prop where
  store : Book u I d dir addr v.heap v.crossings v.fixed
  indexed : Reclaim.Indexed I (ownerMap v.crossings) (faceMap v.crossings d) v.fields
  order : v.crossings.map Record.event=cs
  space : v.heap.keys.card=h.keys.card+3*cs.length+v.fixed.length

theorem assemble (a : base_) (blank : u.Clear h) (origin : u.Addresses I addr cs) (d : Bool) :
    SetUp u I d dir addr h cs (setup u d h cs).ret ∧
      (setup u d h cs).time=89*cs.length+15*(u.source (!d)).length+12 := by
  obtain ⟨time,active,order,length⟩ := provision_all a blank origin d
  obtain ⟨guardTime,guards⟩ := fixed_spec (owners d h cs).ret.1 (u.source (!d))
  have count := congrArg List.length order
  rw [List.length_map] at count
  have total := guards.al.size
  rw [List.length_map,length] at total
  simp only [setup,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
    (fields_spec _).2,time,guardTime,count]
  exact ⟨⟨active.book guards,active.data.indexed active.anchor d,order,total⟩,by omega⟩

theorem SetUp.width {v : Tables} (u_ : SetUp u I d dir addr h cs v) :
    v.fixed.length=(I.side (!d)).toFinset.card ∧ (u.source (!d)).length=v.fixed.length := by
  have l := congrArg List.length (u_.store.active.anchor.primary.points (!d))
  have r := congrArg List.length u_.store.choice.points
  rw [List.length_map] at l r
  exact ⟨u_.store.choice.count,l.trans r.symm⟩

theorem SetUp.count {v : Tables} (u_ : SetUp u I d dir addr h cs v) :
    cs.length=(finiteTags I).card := by
  have data := u_.store.active.data
  have eq : (v.crossings.map Record.tag).toFinset=finiteTags I := by
    ext z
    constructor
    · intro m
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      rw [data.finite r mr]
      exact data.marked mr
    · intro m
      rw [data.all_]
      exact (Finset.mem_filter.mp m).1
  rw [←eq,List.toFinset_card_of_nodup data.once,List.length_map,←u_.order,List.length_map]

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceDirectCreateRows

import Mathlib.Tactic

/-! The shared slots, the public event records and their two source edges suffice to initialize the complete search cache. The two streams share one walk of the slot list. -/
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


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open Startup.Source Startup.Install
open Startup.Catalog
variable {legal : I.Legal} {lay : Layout} {res : Startup.Source.Result}
  {arc : Startup.Archive I d legal} {addr : Tagged → ℕ}
  {cs : List Layout.Crossing} {rs : List Startup.Catalog.Record}
  {g : ReversePatch.Links.Store} {book : Spine.PinTables} {ids : Spine.Markers} {cache : Spine.Cache}
  {ticks cost : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {ss : Sites tab a b}
  {op : CandidateTable (I.side d).toFinset} {rv : Opposite (K:=K) op ss.bands}
  {h : Storage} {n : ℕ}

theorem initialize_fields (table : Startup.Catalog.Records lay I addr rs)
    (covered : Startup.Catalog.Covered I d rs ss)
    (column : ∀q,finiteTag q∈finiteTags I → Column h (addr (finiteTag q),q.1))
    (stored : Spine.Resident g ss rv) (ready : Exchange.Ready ss rv)
    (volume : ArchiveSpace.volume ss rv≤12*n) :
    ∃ids cache ticks,Initialize d g h rs (Spine.rows ss).ret
        (ReversePatch.packet (Spine.hook rv.blocks).ret).ret ids cache ticks ∧
      Spine.Labelled ss ids (publicAt addr) ∧
      Spine.Cached d g cache ss rv ∧ ticks≤2124*n+120 := by
  obtain ⟨xs,cv,valid⟩ := stored
  have walk := copy_spine valid.chain (fun x m => (valid.live _ x).mpr ⟨m,rfl⟩)
  have wide : a.point.1<b.point.1 := by
    obtain ⟨_,_,_,_,rfl,rfl,w,_⟩ := ready.boundaries
    exact w.width
  have seq : rs.map Startup.Catalog.Record.point=crossingPoints ss := by
    simpa only [Startup.Catalog.requested,Startup.Catalog.input,List.filterMap_map,Function.comp_def,crossingPoints] using covered.sequence
  have len : rs.length≤ss.records.length+1 := by
    rw [←List.length_map (f:=Startup.Catalog.Record.point),seq,crossingPoints]
    exact List.length_filterMap_le ..
  have fin (q) (m : q∈crossingPoints ss) : finiteTag q∈finiteTags I := by
    obtain ⟨e,rfl⟩ := Spine.crossing_point m
    exact covered.events e
  have all (q) (m : q∈crossingPoints ss) : Column h ((ownerMap rs q).publicId,q.1) := by
    have eq : (ownerMap rs q).publicId=addr (finiteTag q) := table.located (fin q m)
    rw [eq]
    exact column q (fin q m)
  have keys : (recordHandles rs).ret=Spine.handles (publicAt addr) (crossingPoints ss) := by
    rw [(record_handles _).1,Spine.handles,←seq,List.map_map]
    apply List.map_congr_left
    intro r m
    exact (table.address _ m).trans (congrArg addr (table.finite _ m))
  obtain ⟨done,bound⟩ := Spine.register_initial (ids:=fun _ => 0) (pub:=publicAt addr)
    cv valid wide (fun q m => column q (fin q m))
  rw [←keys] at done bound
  have jobs := table.contains d
  obtain ⟨written,used⟩ := table.edge_rows d
  rw [seq] at jobs written
  obtain ⟨both,attach⟩ := Spine.attach_initial (faces:=noEdges) cv valid wide jobs all
  rw [←written] at both attach
  obtain ⟨slots,charged⟩ := Spine.build_slots d (both.faces_ ready) ready ⟨_,cv,valid⟩
  have count := (count_le ss rv).trans volume
  have nc := cv.length.trans_le count
  rw [(Spine.rows_read _).1,(Spine.hook_read _).1,(ReversePatch.prepare _).1]
  refine ⟨_,_,_,⟨_,_,walk,rfl,rfl,rfl⟩,done,?_,?_⟩
  · simp only [installCache,TimeM.ret_bind,TimeM.ret_pure]
    exact ⟨both,slots⟩
  · simp only [installCache,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,used,(record_handles _).2]
    unfold ArchiveSpace.volume at volume
    unfold ReversePatch.held at charged
    omega

end Direct

end DCH.Merger.Physical.PaperReplace

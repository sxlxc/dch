module

public import DCH.Merger.Machine.ReplaceLostStart

/-! Allocate the two contact fields on each source vertex. Use the crossing records and the two streams of the initial mount to populate them. -/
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


namespace Startup.Catalog
open Links
variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {ss : Sites tab a b} {op : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) op ss.bands}
  {xs : Tape} {g : Links.Store} {j : Links.Ref}
  {h : Storage} {rs : List Record} {u : Source.Layout} {dir : ℕ}
  {addr : Tagged→ℕ} {fs : List (Point × ℕ)} {n : ℕ}


def noEdges : Spine.EdgeFields :=
  ⟨fun _ => ⟨0,0,none⟩,fun _ => ⟨0,0,none⟩⟩

def installCache (d : Bool) (g : Links.Store) (h : Storage) (rs : List Record)
    (xs front back : Tape) : TimeM ℕ Spine.Cache := do
  TimeM.tick 5
  let entries ← recordEdges d rs
  let facing ← Spine.attachEdges g h noEdges xs entries
  let slots ← Spine.buildSlots d g facing front back
  return ⟨facing,slots⟩

def Initialize (d : Bool) (g : Links.Store) (h : Storage) (rs : List Record)
    (front back : Tape) (ids : Spine.Markers) (cache : Spine.Cache) (time : ℕ) :=
  ∃xs ticks,CopySpine g (g.next none) xs ticks ∧
    let call := Spine.register g h (fun _ => 0) xs (recordHandles rs).ret
    let data := installCache d g h rs xs front back
    ids=call.ret ∧ cache=data.ret ∧ time=4+ticks+(recordHandles rs).time+call.time+data.time

theorem Book.initialize (table : Book u I d dir addr h rs fs)
    (covered : Covered I d rs ss) (stored : Spine.Resident g ss rv)
    (ready : Exchange.Ready ss rv) (volume : ArchiveSpace.volume ss rv≤12*n) :
    ∃ids cache ticks,Initialize d g h rs (Spine.rows ss).ret
        (ReversePatch.packet (Spine.hook rv.blocks).ret).ret ids cache ticks ∧
      Spine.Labelled ss ids (publicEvent (ownerMap rs)) ∧
      Spine.Cached d g cache ss rv ∧ ticks≤2124*n+120 := by
  obtain ⟨ids,tm,⟨ys,read_,copy,hit,fee⟩,labels,cost⟩ := table.fill covered stored ready.boundaries volume
  obtain ⟨xs,cv,valid⟩ := stored
  have walk := copy_spine valid.chain (fun x m => (valid.live _ x).mpr ⟨m,rfl⟩)
  cases copy.functional walk
  have wide : a.point.1<b.point.1 := by
    obtain ⟨_,_,_,_,rfl,rfl,w,_⟩ := ready.boundaries
    exact w.width
  have seq : rs.map Record.point=crossingPoints ss := by
    simpa only [requested,input,List.filterMap_map,Function.comp_def,crossingPoints] using covered.sequence
  have len : rs.length≤ss.records.length+1 := by
    rw [←List.length_map (f:=Record.point),seq,crossingPoints]
    exact List.length_filterMap_le ..
  have all (q) (m : q∈crossingPoints ss) : Column h ((ownerMap rs q).publicId,q.1) := by
    obtain ⟨e,rfl⟩ := Spine.crossing_point m
    exact (table.crossing (covered.events e)).2.1
  have jobs := table.active.data.contains d
  obtain ⟨written,used⟩ := table.active.data.edge_rows d
  rw [seq] at jobs written
  obtain ⟨both,attach⟩ := Spine.attach_initial (faces:=noEdges) cv valid wide jobs all
  rw [←written] at both attach
  obtain ⟨slots,charged⟩ := Spine.build_slots d (both.faces_ ready) ready ⟨_,cv,valid⟩
  have count := (count_le ss rv).trans volume
  have nc := cv.length.trans_le count
  rw [(Spine.rows_read _).1,(Spine.hook_read _).1,(ReversePatch.prepare _).1]
  refine ⟨_,_,_,⟨_,_,copy,hit,rfl,rfl⟩,labels,?_,?_⟩
  · simp only [installCache,TimeM.ret_bind,TimeM.ret_pure]
    exact ⟨both,slots⟩
  · simp only [installCache,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,used]
    unfold ArchiveSpace.volume at volume
    unfold ReversePatch.held at charged
    omega

end Startup.Catalog

end DCH.Merger.Physical.PaperReplace

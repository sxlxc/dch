module

public import DCH.Merger.Machine.ReplaceMarkerTrace
public import DCH.Merger.Machine.ReplaceStartReturn

/-! Install public references from the ordered crossing records.
The input to the walk is a header and the records emitted by the catalog.
It needs no table lookup by point or a supplied list of spine nodes. -/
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
variable {U W : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable U}
  {a b : SiteEnd U W G} {ss : Sites tab a b} {op : CandidateTable W}
  {rv : Opposite (K:=K) op ss.bands}
  {xs : Tape} {g : Links.Store} {j : Links.Ref}
  {h : Storage} {rs : List Record} {u : Source.Layout} {dir : ℕ}
  {addr : Tagged→ℕ} {fs : List (Point × ℕ)} {n : ℕ}

inductive CopySpine (g : Links.Store) : Links.Ref → Tape → ℕ → Prop
  | stop : CopySpine g none [] 1
  | cell {q x tail ticks} (read_ : g.payload (some q)=some x)
      (walk : CopySpine g (g.next (some q)) tail ticks) :
      CopySpine g (some q) (x::tail) (ticks+8)

theorem copy_spine (path : Links.Path g j xs none)
    (live : ∀x∈xs,g.payload (ref x)=some x) :
    CopySpine g (g.next j) xs (8*xs.length+1) := by
  induction xs generalizing j with
  | nil =>
    rw [(path_nil.mp path).1]
    exact .stop
  | cons x xs ih =>
    obtain ⟨one,tail⟩ := path_cons.mp path
    rw [one.1,List.length_cons,show 8*(xs.length+1)+1=8*xs.length+1+8 by omega]
    exact .cell (live _ List.mem_cons_self) (ih tail (fun _ m => live _ (.tail _ m)))

def recordHandles : List Record → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; pure []
  | r::tail => do
    TimeM.tick 6
    let xs ← recordHandles tail
    pure (r.owner.publicId::xs)

theorem record_handles (rs : List Record) :
    (recordHandles rs).ret=rs.map (fun r => r.owner.publicId) ∧ (recordHandles rs).time=6*rs.length+1 := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    simp only [recordHandles,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.time_pure,
      TimeM.ret_pure,ih.1,ih.2,List.map_cons,List.length_cons]
    exact ⟨trivial,by omega⟩

def Fill (g : Links.Store) (h : Storage) (rs : List Record) (ids : Spine.Markers) (time : ℕ) :=
  ∃xs ticks,CopySpine g (g.next none) xs ticks ∧
    let call := Spine.register g h (fun _ => 0) xs (recordHandles rs).ret
    ids=call.ret ∧ time=4+ticks+(recordHandles rs).time+call.time

theorem Book.fill (table : Book u I d dir addr h rs fs)
    (covered : Covered I d rs ss) (stored : Spine.Resident g ss rv)
    (bracket : Exchange.Braced a b K) (volume : ArchiveSpace.volume ss rv≤12*n) :
    ∃ids ticks,Fill g h rs ids ticks ∧
      Spine.Labelled ss ids (publicEvent (ownerMap rs)) ∧ ticks≤480*n+40 := by
  obtain ⟨xs,cv,valid⟩ := stored
  have walk := copy_spine valid.chain (fun x m => (valid.live _ x).mpr ⟨m,rfl⟩)
  have wide : a.point.1<b.point.1 := by
    obtain ⟨_,_,_,_,rfl,rfl,w,_⟩ := bracket
    exact w.width
  have seq : rs.map Record.point=crossingPoints ss := by
    simpa only [requested,input,List.filterMap_map,Function.comp_def,crossingPoints] using covered.sequence
  have len : rs.length≤ss.records.length+1 := by
    rw [←List.length_map (f:=Record.point),seq,crossingPoints]
    exact List.length_filterMap_le ..
  let pub := publicEvent (ownerMap rs)
  have all (q) (m : q∈crossingPoints ss) : Column h ((pub q).addr,q.1) := by
    obtain ⟨x,_,hit⟩ := List.mem_filterMap.mp m
    cases x with
    | selected => simp [ownerKey,crossingOf] at hit
    | equality f =>
      obtain rfl : f.point=q := by simpa [ownerKey,crossingOf] using hit
      exact (table.crossing (covered.events f)).2.1
  have keys : (recordHandles rs).ret=Spine.handles pub (crossingPoints ss) := by
    rw [(record_handles _).1,Spine.handles,←seq,List.map_map]
    apply List.map_congr_left
    intro r m
    exact (congrArg OwnerPair.publicId (table.active.data.pair m)).symm
  obtain ⟨done,bound⟩ := Spine.register_initial (ids:=fun _ => 0) cv valid wide all
  have count := (count_le ss rv).trans volume
  rw [←cv.length] at count
  rw [←keys] at done bound
  refine ⟨_,_,⟨_,_,walk,rfl,rfl⟩,done,?_⟩
  rw [(record_handles _).2]
  unfold ArchiveSpace.volume at volume
  omega

end Startup.Catalog

end DCH.Merger.Physical.PaperReplace

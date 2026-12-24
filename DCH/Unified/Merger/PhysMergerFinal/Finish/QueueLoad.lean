module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.QueueClip
import Mathlib.Tactic

/-! Reconstruct the bridge queue from the prepared rows, with no archived auxiliary tickets and the registers supplied by the front half. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

theorem slot_read (rows : QueueRows h ys) (m : e ∈ ys) :
    h.lookup e.slot = some e.row ∧ e.row 2 = .ptr e.query.sep := by
  induction ys with
  | nil => contradiction
  | cons z ys ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨rows.1,rows.2.1⟩
    exact ih rows.2.2.2 m

theorem slot_nodup (rows : QueueRows h ys) (sep : (dividers ys).Nodup) :
    (ys.map Event.slot).Nodup := by
  induction ys with
  | nil => simp
  | cons z ys ih =>
    obtain ⟨lk,key,_,tail⟩ := rows
    have nd := List.nodup_cons.mp sep
    refine List.nodup_cons.mpr ⟨?_,ih tail nd.2⟩
    intro m
    obtain ⟨e,me,eq⟩ := List.mem_map.mp m
    obtain ⟨rd,addr⟩ := slot_read tail me
    rw [eq] at rd
    have hit := Word.ptr.inj (addr.symm.trans ((congrFun (Option.some.inj (rd.symm.trans lk)) 2).trans key))
    exact nd.1 (List.mem_map.mpr ⟨_,me,hit⟩)

theorem before_clip {pool : Finset Point} (old : LocalSearch.Stream h phy pool [] ys)
    (m : e ∈ ys) : (∃ base, Schedule.Valid base pool [] e) ∧ Nonempty (Clipped phy e) := by
  induction ys with
  | nil => contradiction
  | cons z ys ih =>
    obtain ⟨_,_,valid,cl,_,tail⟩ := old
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨valid,cl⟩
    exact ih tail m

theorem new_stream {pool : Finset Point} (rows : QueueRows h ys)
    (each : ∀ e ∈ ys, (∃ base, Schedule.Valid base pool [] e) ∧
      Nonempty (Clipped phy e) ∧ e.slot ∉ phy) :
    LocalSearch.Stream h phy pool [] ys := by
  induction ys with
  | nil => trivial
  | cons z ys ih =>
    obtain ⟨ok,cl,off⟩ := each _ List.mem_cons_self
    exact ⟨rows.1,rows.2.2.1,ok,cl,off,ih rows.2.2.2 fun _ m => each _ (.tail _ m)⟩

theorem WiredBatch.queue (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (search : Bridge.Searches job events div)
    (rows : QueueField job events post finalHeap) :
    Nonempty (QueueInput (queueStart finalHeap events) (emitted events)
      finalHeap (queuePhy finalHeap div job.ext)) := by
  have dis : div.Disjoint job.ext := fun i m n =>
    batch.scrub.before.boxes _ m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl n))))
  have outside (i : ℕ) (m : i ∈ (emitted events).map Event.slot) : i ∉ div ∪ job.ext := by
    have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
      rwa [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset]
    intro n
    rcases Finmap.mem_union.mp n with dv|ext
    · exact batch.input.dividersSeparate _ dv (Finmap.mem_union.mpr (.inl ev))
    exact batch.scrub.before.separate _ ev (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ext))))
  have live (i) (m : i ∈ dividers (emitted events)) : i ∈ div :=
    Finmap.mem_keys.mp (batch.input.keys.symm ▸ List.mem_toFinset.mpr m)
  refine ⟨⟨⟨∅,[],J.points,⟨by simp [queueStart],by intro i m;rw [←Finmap.mem_keys] at m;simp at m⟩,
    rfl,by simp,by simp,by simp,?_,slot_nodup batch.input.queue batch.input.unique,phy_sub,rfl,rfl⟩,
    batch.input.unique,fun {_} m n => outside _ m (Finmap.mem_union.mpr (.inl (live _ n))),?_⟩⟩
  · apply new_stream (batch.input.queue.move rows.events_in)
    intro e m
    obtain ⟨v,mv,tail,eq⟩ := Ticket.from_collect m
    obtain ⟨⟨base,ok⟩,⟨clip⟩⟩ := before_clip search.stream mv
    obtain ⟨τ,all⟩ := search.located.exists
    have hit := batch.after_.originals.1
    have mem : e ∈ ps.map CrossingWire.Item.event := by rwa [hit]
    obtain ⟨point,mp,equal⟩ := List.mem_map.mp mem
    have pub : Ticket.Published job div e point.edges := equal ▸ batch.marks _ mp
    refine ⟨⟨base,by rw [eq];exact Ticket.relink_valid ok tail⟩,
      rows.clipped pub dis batch.after_.fields (τ:=τ) ?_ ?_,
      phy_off (outside _ (List.mem_map_of_mem m))⟩
    · rw [eq];exact Ticket.relink_located (all _ mv) tail
    rw [eq];exact Emit.relink_clip clip
  intro i m
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp
    (batch.after_.dividerDomain.symm ▸ List.mem_toFinset.mpr m))
  exact Finmap.mem_of_lookup_eq_some (rows.dividers_in _ _ rd)

end DCH.Unified.Merger.PhysMergerFinal.Finish

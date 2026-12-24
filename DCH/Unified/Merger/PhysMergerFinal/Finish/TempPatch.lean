module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TempQueue
import Mathlib.Tactic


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

open TaggedLane
variable {words : Cost.Words} {patched : Heap} {jump : Bypasses}

open Bridge (retarget Solution Located)
variable {pick : Event → Update.Query} {es : List Event}


theorem WiredBatch.temp_queue (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (rows : QueueField job events post finalHeap)
    (tmp : Temp job finalHeap words patched jump)
    (free : ∀ i ∈ (emitted events).map Event.slot ++ dividers (emitted events), Away job.data i)
    (ok : ∀ e ∈ emitted events, Solution (queuePhy patched div job.ext) J.points e (pick e)) :
    Nonempty (QueueInput (queueStart patched events) (useQueries pick (emitted events))
      patched (queuePhy patched div job.ext)) := by
  have outside (i : ℕ) (m : i ∈ (emitted events).map Event.slot) : i ∉ div ∪ job.ext := by
    have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
      rwa [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset]
    intro n
    rcases Finmap.mem_union.mp n with dv|ext
    · exact batch.input.dividersSeparate _ dv (Finmap.mem_union.mpr (.inl ev))
    exact batch.scrub.before.separate _ ev (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ext))))
  have live (i) (m : i ∈ dividers (emitted events)) : i ∈ div :=
    Finmap.mem_keys.mp (batch.input.keys.symm ▸ List.mem_toFinset.mpr m)
  have sep (e) (m : e ∈ emitted events) := (ok e m).2.1
  have q : Contains (CrossingWire.eventHeap (emitted events)) patched := by
    intro i r lk
    have mem : i ∈ (emitted events).map Event.slot := by
      have n := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
      rwa [CrossingWire.eventHeap_keys,List.mem_toFinset] at n
    exact (tmp.rest _ (free _ (List.mem_append_left _ mem))).trans (rows.events_in _ _ lk)
  refine ⟨⟨⟨∅,[],J.points,⟨by simp [queueStart],by intro i m;rw [←Finmap.mem_keys] at m;simp at m⟩,
    rfl,by simp,by simp,by simp,?_,?_,phy_sub,?_,rfl⟩,?_,?_,?_⟩⟩
  · apply new_stream (same_rows sep (batch.input.queue.move q))
    intro e m
    obtain ⟨e',n,rfl⟩ := List.mem_map.mp m
    exact ⟨(ok e' n).2.2.1,(ok e' n).2.2.2,phy_off (outside e'.slot (List.mem_map_of_mem n))⟩
  · rw [same_slots]
    exact slot_nodup batch.input.queue batch.input.unique
  · rw [headE,same_slots]
    rfl
  · rw [same_dividers sep]
    exact batch.input.unique
  · rw [same_slots,same_dividers sep]
    exact fun {_} m n => outside _ m (Finmap.mem_union.mpr (.inl (live _ n)))
  rw [same_dividers sep]
  intro i m
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp
    (batch.after_.dividerDomain.symm ▸ List.mem_toFinset.mpr m))
  rw [←Finmap.mem_keys,tmp.effect.keys,Finmap.mem_keys]
  exact Finmap.mem_of_lookup_eq_some (rows.dividers_in _ _ rd)

namespace Block
variable {r : Block.Frame (3+N)} {q : Routed r y events div initial final s a elapsed work}

theorem Records.patchable {ctx : Context q} (c : Records q ctx) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (search : Bridge.Searches job events div)
    (rec_ : Cost.Recorded words job.x job.lo job.a.pivot job.hi) :
    Cost.Patchable c.plan words := by
  have batch := ctx.batch
  have row := batch.queue_field actual edit c.inputs c.wl c.er
  obtain ⟨⟨prep⟩,_⟩ := batch.propose actual edit c.inputs c.wl c.er search c.win
  obtain ⟨patched,jump,tmp⟩ := temporary actual edit nil rec_ prep.tracks
  have all : ∀ᶠ τ in levels, ∃ first : First a (middle r) elapsed τ,
      Nonempty (Passage first s y events div initial final work) := by
    filter_upwards [q.selected.passages] with τ pass
    obtain ⟨first,w,_⟩ := pass
    exact ⟨first,⟨w⟩⟩
  have each (e) (m : e ∈ emitted events) :
      ∃ qry, Solution (queuePhy patched div job.ext) J.points e qry ∧
        contacts (retarget e qry) = contacts e ∧ ∀ᶠ τ in levels, Located job.data (retarget e qry) τ := by
    have mem : e ∈ ctx.items.map CrossingWire.Item.event := by rwa [batch.after_.originals.1]
    obtain ⟨point,mp,equal⟩ := List.mem_map.mp mem
    have pub : Ticket.Published job div e point.edges := equal ▸ batch.marks _ mp
    exact tmp.solve edit all search m (tmp.divider row pub batch.after_.fields
      (prep.wire.free _ (List.mem_append_right _ (List.mem_map_of_mem m))))
  let pick (e : Event) := if m : e ∈ emitted events then (each e m).choose else e.query
  have eq (e) (m : e ∈ emitted events) : pick e = (each e m).choose := dite_eq_left m
  have ok (e) (m : e ∈ emitted events) :
      Solution (queuePhy patched div job.ext) J.points e (pick e) := by
    rw [eq _ m];exact (each e m).choose_spec.1
  have hits (e) (m : e ∈ emitted events) : contacts (retarget e (pick e)) = contacts e := by
    rw [eq _ m];exact (each e m).choose_spec.2.1
  have loc (e) (m : e ∈ emitted events) :
      ∀ᶠ τ in levels, Located job.data (retarget e (pick e)) τ := by
    rw [eq _ m];exact (each e m).choose_spec.2.2
  have assign := same_wire (pick:=pick) (fun _ m => (ok _ m).2.1) hits prep.wire
  exact ⟨by rw [rec_.nodes.center,rec_.nodes.zero];simp,rfl,patched,queuePhy patched div job.ext,
    useQueries pick (emitted events),tmp.run,tmp.effect.keys,
    batch.temp_queue row tmp prep.wire.free ok,same_slots ..,same_dividers (fun _ m => (ok _ m).2.1),
    assign,tmp.resolved ok hits loc,tmp.undo _ assign.free⟩
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish

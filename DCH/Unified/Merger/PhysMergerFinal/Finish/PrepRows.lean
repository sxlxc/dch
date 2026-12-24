module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Fresh
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLocator
import Mathlib.Tactic

/-! Neither preparation disturbs the queue, wired cells, or new archive. Search rows and caches also stay in place. -/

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

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

def activeRows (boxes post archive : Heap) (events : List Event) :=
  boxes ∪ (post ∪ (CrossingWire.eventHeap (emitted events) ∪ archive))

theorem WiredBatch.partition (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg) :
    Split wire.heap (activeRows boxes post archive events) (g ∪ f) := by
  have part := a.after_.inventory.split
  have middle := a.after_.inventory.disjoint
  refine ⟨by rw [part.eq];simp only [wireFrame,activeRows,Finmap.union_assoc],?_⟩
  rw [activeRows,rows_disjoint_union_left,rows_disjoint_union_left,rows_disjoint_union_left]
  have ext {i : ℕ} (m : i ∈ g ∪ f) :
      i ∈ CrossingWire.eventHeap (emitted events) ∪ wireFrame archive g f :=
    Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr m)))
  exact ⟨fun _ m n => part.sep _ m (Finmap.mem_union.mpr (.inr (ext n))),
    fun _ m n => middle _ m (ext n),
    fun _ m n => a.input.split _ m (Finmap.mem_union.mpr (.inr n)),
    a.scrub.after_.blocks⟩

theorem WiredBatch.off (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (m : i ∈ activeRows boxes post archive events) : i ∉ bg.ext := by
  intro n
  have hit : i ∈ g := Finmap.mem_keys.mp (a.scrub.batch.keys.symm ▸ Finmap.mem_keys.mpr n)
  exact a.partition.sep _ m (Finmap.mem_union.mpr (.inl hit))

theorem Retiring.Choice.Fits.in_ext {m : TieBookWrapper.Mem}
    {z : Choice job d} {input : z.Input} {l : Preparation (cutHeadField d) d m}
    (a : Choice.Fits input l) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (hit : i ∈ l.writeRows) :
    ∃ r, job.ext.lookup i = some r ∧ ∃ o, r 0 = optPtr o := by
  simp only [Preparation.writeRows,a.retired,a.vertices,laneTail,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at hit
  have cut (m : i ∈ z.cs.map Cut.addr) :
      ∃ r, job.ext.lookup i = some r ∧ ∃ o, r 0 = optPtr o := by
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,lk,head,_⟩ := (surviving_shadow actual edit _).payload (z.inc mc)
    exact ⟨_,lk,some c.left.cache,head⟩
  rcases hit with (e|e)|e
  · exact cut (List.mem_of_head? e)
  · exact cut (List.mem_of_getLast? e)
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  obtain ⟨_,lk,head,_⟩ := job.post.nodes d q ((sub_lane z.span).subset mq)
  exact ⟨_,lk,_,head⟩

theorem Retiring.Choice.Fits.touched {m : TieBookWrapper.Mem}
    {z : Choice job d} {input : z.Input} {l : Preparation (cutHeadField d) d m}
    (a : Choice.Fits input l) (hit : i ∈ l.writeRows) : i ∈ limbs job d := by
  simp only [Preparation.writeRows,a.retired,a.vertices,laneTail,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at hit
  have cut (m : i ∈ z.cs.map Cut.addr) : i ∈ limbs job d := by
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
    exact limb_cut (z.inc mc) List.mem_cons_self
  rcases hit with (e|e)|e
  · exact cut (List.mem_of_head? e)
  · exact cut (List.mem_of_getLast? e)
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact limb_loc ((sub_lane z.span).subset mq) List.mem_cons_self

theorem Retiring.Pair.prepared {m : TieBookWrapper.Mem}
    (a : Pair west east m) (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (live : i ∈ m.heap)
    (off : ∀ r, job.ext.lookup i = some r → ∀ o, r 0 ≠ optPtr o) :
    a.r.output.heap.lookup i = m.heap.lookup i := by
  refine a.read_at_end (X:={i}) (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr live))
    (Finset.disjoint_singleton_left.mpr ?_) (Finset.disjoint_singleton_left.mpr ?_) _ (by simp)
  · intro hit
    obtain ⟨_,lk,_,eq⟩ := a.left.in_ext actual edit hit
    exact off _ lk _ eq
  intro hit
  obtain ⟨_,lk,_,eq⟩ := a.right.in_ext actual edit hit
  exact off _ lk _ eq

theorem WiredBatch.rows (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (m : i ∈ activeRows boxes post archive events) :
    pair.r.output.heap.lookup i = wire.heap.lookup i :=
  by
    have live : i ∈ wire.heap := a.partition.eq ▸ Finmap.mem_union.mpr (.inl m)
    have miss (d) : i ∉ limbs job d :=
      fun h => a.off m (Finmap.mem_keys.mp (bg.limbs_in d actual edit h))
    exact pair.read_at_end (X:={i}) (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr live))
      (Finset.disjoint_singleton_left.mpr (fun n => miss _ (pair.left.touched n)))
      (Finset.disjoint_singleton_left.mpr (fun n => miss _ (pair.right.touched n))) _ (by simp)

theorem WiredBatch.core (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩) (m : v ∈ job.data.all) :
    pair.r.output.heap.lookup v.node = job.ext.lookup v.node ∧
      pair.r.output.heap.lookup v.cache = job.ext.lookup v.cache := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨_,rd,head,_⟩ := node_info md
  obtain ⟨_,lk,_⟩ := cache_fields job md
  have node := a.inc _ _ ((a.scrub.batch.node (d:=d)
    (List.mem_map_of_mem (f:=Loc.node) md)).1.trans rd)
  have cache := a.inc _ _ ((a.scrub.batch.lane d _ md).2.trans lk)
  refine ⟨(pair.prepared actual edit (Finmap.mem_of_lookup_eq_some node) ?_).trans (node.trans rd.symm),
    (pair.cache actual edit m (Finmap.mem_of_lookup_eq_some cache)).trans (cache.trans lk.symm)⟩
  intro r eq o
  cases Option.some.inj (eq.symm.trans rd)
  rw [head]
  cases o <;> simp [optPtr]

end DCH.Unified.Merger.PhysMergerFinal.Finish

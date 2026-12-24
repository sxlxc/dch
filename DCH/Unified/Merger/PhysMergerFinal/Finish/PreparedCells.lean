module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveRows
import Mathlib.Tactic

/-! Collect the lookup equations after the two preparations and two archive links. Crossing headers change only in the previous pointer. -/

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

def rebind (h : Heap) (j : Job) : Job :=
  {j with before := ((h.lookup j.site.addr).getD (fun _ => .nil)) 0}

def reheader (h : Heap) (jobs : List Job) := jobs.map (rebind h)

@[simp] theorem reheader_boxes (h : Heap) (jobs : List Job) :
    (reheader h jobs).map Job.box = jobs.map Job.box := by rw [reheader,List.map_map];rfl

@[simp] theorem reheader_sites (h : Heap) (jobs : List Job) :
    sites (reheader h jobs) = sites jobs := by rw [DisjointCoreBack.sites,reheader,List.map_map];rfl

theorem WiredBatch.keep_ext (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (m : i ∈ bg.ext) : (siteLinkHeap w e' k).lookup i = k.lookup i :=
  a.kept w₀ e₀ (fun n => a.off (aux_in (.inl n)) m) (fun n => a.off (aux_in (.inr n)) m)

theorem WiredBatch.queue_field (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e') :
    QueueField job events post (siteLinkHeap w e' pair.r.output.heap) := by
  have inv := a.after_.inventory
  have active (i) (m : i ∈ post ∨ i ∈ CrossingWire.eventHeap (emitted events)) :
      i ∈ activeRows boxes post archive events ∧ i ∉ archive ∧ i ∉ boxes := by
    rcases m with m|m
    · exact ⟨Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))),
        fun n => inv.disjoint _ m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl n)))),
        fun n => inv.split.sep _ n (Finmap.mem_union.mpr (.inl m))⟩
    exact ⟨Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))))),
      fun n => a.input.split _ m (Finmap.mem_union.mpr (.inl n)),
      fun n => inv.split.sep _ n (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))))⟩
  constructor
  · intro i r rd
    obtain ⟨m,off,away⟩ := active i (.inr (Finmap.mem_of_lookup_eq_some rd))
    rw [a.kept w₀ e₀ off away,a.rows actual edit pair m]
    exact (swapSplit inv.split).read (TieBookWrapper.rightRead inv.disjoint (TieBookWrapper.leftRead rd))
  · intro i r rd
    obtain ⟨m,off,away⟩ := active i (.inl (Finmap.mem_of_lookup_eq_some rd))
    rw [a.kept w₀ e₀ off away,a.rows actual edit pair m]
    exact (swapSplit inv.split).read (TieBookWrapper.leftRead rd)
  · intro v mv
    obtain ⟨d,md⟩ := Ticket.locate mv
    obtain ⟨_,rd,_⟩ := node_info md
    rw [a.keep_ext w₀ e₀ (Finmap.mem_of_lookup_eq_some ((bg.nodes _ mv).trans rd))]
    exact (a.core actual edit pair mv).1
  intro v mv
  obtain ⟨d,md⟩ := Ticket.locate mv
  obtain ⟨_,rd,_⟩ := cache_fields job md
  rw [a.keep_ext w₀ e₀ (bg.cache actual edit md)]
  exact (a.core actual edit pair mv).2

theorem WiredBatch.header_idx (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (m : i ∈ sites jobs) : i ∈ boxes := by
  rw [a.order.sites] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact Finmap.mem_keys.mp (a.after_.inventory.allocated.symm ▸ List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨_,mz,CrossingWire.header_mem z⟩))

theorem WiredBatch.header (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e') {j : Job}
    (m : j ∈ jobs) (rd : wire.heap.lookup j.site.addr = some (siteRow j.site j.before j.after_)) :
    let dst := siteLinkHeap w e' pair.r.output.heap
    dst.lookup j.site.addr = some (siteRow j.site (rebind dst j).before j.after_) := by
  intro dst
  have live := a.header_idx (List.mem_map_of_mem m)
  have apart : j.site.addr ∉ archive := fun hit => a.outside hit live
  have keep : Fields wire.heap dst j.site.addr (fun f => f ≠ 0) :=
    (Fields.of_eq (a.rows actual edit pair (aux_in (.inr live)))).trans
      ((link_fields (s:=w) (fun hit => apart (w₀.live _ hit))).trans
        (link_fields (s:=e') (fun hit => apart (e₀.live _ hit))))
  obtain ⟨q,lk,fields⟩ := keep _ rd
  simp only [rebind,lk,Option.getD_some,Option.some.injEq]
  funext j
  fin_cases j
  · rfl
  all_goals apply fields;decide

end DCH.Unified.Merger.PhysMergerFinal.Finish

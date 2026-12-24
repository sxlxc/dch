module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneSpare
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSealed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOverlay
import Mathlib.Tactic

/-! Archive reindexing skips locators and caches and only touches the incident ledger and site rows. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out}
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

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


theorem Replayed.still (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) (at_ : i = v.addr ∨ i = v.cache) :
    a'.join.t.heap.lookup i = a'.run.base.lookup i := by
  obtain ⟨us,vs,done,eq⟩ := replay.written
  have safe := replay.data.projection.no_lane actual edit a'.loc mv at_
  have val : OnLane x i := by
    refine ⟨DisjointCoreCreate.Relabel.loc tags v,?_,at_⟩
    rw [replay.data.projection.all]
    exact List.mem_map_of_mem mv
  have stable {M : Layout} {P : ℕ → Prop} {l : DisjointCoreBack.Segment}
      {g : Heap} {j : Fin 10} {us} {z : Heap}
      (frame : Margin M P x g l) (tr : Audit M P l z j us)
      (s : ¬ M.mutable i) : ((replaces l us).result j z).lookup i = z.lookup i := by
    have off : Unwritten l i := Indexing.untouched (fun n => (frame.side i n).2.2.2 val)
      (fun n => (frame.rows i n).2.2 val)
    exact (off.keep _ j).trans ((tr.only.keeps z).2 _ s)
  rw [eq]
  refine Eq.trans ?_ (replay.steady.2 _ safe)
  exact (stable replay.context.high done.east safe).trans (stable replay.context.low done.west safe)

theorem tip_cache {st : Tip.Scratch} (step : Stationary.Tried job d g st)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) :
    st.heap.lookup v.cache = g.lookup v.cache := by
  rcases step.changes with same|⟨c,mc,x,mx,eq⟩
  · rw [same]
  obtain ⟨sd,m⟩ := Ticket.locate mv
  have off (z) (mz : z ∈ c.ids) : v.cache ≠ z := by
    intro hit
    exact (locator_off (surviving_shadow actual edit b) m (List.Subset.refl _)).2
      (List.mem_flatMap.mpr ⟨_,mc,hit.symm ▸ mz⟩)
  rw [eq,updField_lookup_ne _ _ (mt Option.some.inj (cache_ne job m mx).symm),
    updField_lookup_ne _ _ (mt Option.some.inj (off _ List.mem_cons_self).symm),
    Finmap.lookup_insert_of_ne _ (off (tip d c).cache (by cases d <;> simp [Cut.ids,tip]))]

theorem Replayed.full_cache (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (mv : v ∈ job.data.all) :
    a'.dst.lookup v.cache = job.ext.lookup v.cache := by
  have other (fl : flip = true) : v.cache ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    obtain ⟨_,w⟩ := Ticket.locate mv
    obtain ⟨_,n⟩ := Ticket.locate mq
    rw [←e]
    exact cache_ne job w n
  obtain ⟨_,_,left,right,eq⟩ := a'.shorten actual edit old
  rw [eq,detached_off other,tip_cache right actual edit mv,tip_cache left actual edit mv,
    replay.still actual edit mv (.inr rfl),a'.base_cache actual edit mv]

theorem sewn_read (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (nd : (x.ids c.plan.hull.root).Nodup)
    (live : ∀ j ∈ x.bodyIds, j ∈ a'.sewn D name)
    (mi : i ∈ x.bodyIds) (off : i ∉ x.all.map Loc.addr) :
    (a'.sewn D name).lookup i = a'.dst.lookup i := by
  have ne : i ≠ c.win.root := fun e => (List.nodup_cons.mp nd).1 (e ▸ mi)
  have halo := outside_rim (win:=c.win) rim.1 rim.2.2.2.1 ne off
  have keep := Hull.unaffected (h:=a'.core) halo
  rw [Hull.Window.body,Finmap.lookup_erase_ne halo.1] at keep
  have m := live _ mi
  rw [← Finmap.mem_keys,a'.core_keys,Finmap.mem_keys] at m
  exact keep.trans (a'.core_read m)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

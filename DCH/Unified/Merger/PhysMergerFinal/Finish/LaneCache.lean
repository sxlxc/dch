module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneRows
import Mathlib.Tactic

/-! The cache table of the sewn output, after removing its lane overlay. -/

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


private theorem site_six {p : Patch} (m : p ∈ (SpineCore.schedule x))
    (hit : (6 : Fin 10) = p.a ∨ (6 : Fin 10) = p.b) :
    p.addr ∈ x.both.flatMap SiteData.ids := by
  have site (b : Bool) (n : p ∈ (SpineCore.jobs x b .site).map Phase.site.patch) :
      p.addr ∈ x.both.flatMap SiteData.ids := by
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp n
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    have mem : z ∈ x.both := by cases b <;> simp [Data.both,mz]
    refine List.mem_flatMap.mpr ⟨z,mem,?_⟩
    cases eq : z.owner <;> simp [siteEntry,Phase.patch,SiteData.ids,eq]
  simp only [SpineCore.schedule,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m
  all_goals try exact site _ m
  all_goals
    obtain ⟨⟨_,j⟩,_,rfl⟩ := List.mem_map.mp m
    cases j <;> simp +decide [Phase.patch] at hit

private theorem plain_cache (nd : x.bodyIds.Nodup) (mv : v ∈ x.all)
    (empty : v.incident = none)
    (low : ∀ j : Fin 10, j.val < 6 → row j = cacheRow v j)
    (back : row 6 = .ptr v.addr) (off : row 7 = .nil) (free : row 9 = .nil) :
    rewind x v.cache row = cached v := by
  have no : ¬ port x v.cache 6 := by
    rintro ⟨p,m,eq,hit⟩
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem mv)))) _ (site_six m hit) eq.symm
  funext j
  by_cases small : j.val < 6
  · have n : ¬port x v.cache j := fun h => small.not_ge h.high
    have ne : j ≠ 7 := by intro eq;subst j;contradiction
    rw [rewind,ite_eq_right n,low _ small,cached,Function.update_of_ne ne]
  have pin : port x v.cache 8 := cache_port (List.mem_map_of_mem mv)
  fin_cases j <;> first | contradiction | simp +decide [rewind,cached,empty,optPtr,cacheRow,back,no,off,pin,free]

theorem Replayed.raw_cache (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (free : job.x.Unanchored) (vacant : x.Unanchored)
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (nd : (x.ids c.plan.hull.root).Nodup)
    (live : ∀ i ∈ x.bodyIds, i ∈ a'.sewn D name) :
    ∀ v ∈ x.all, ∃ q, (a'.sewn D name).lookup v.cache = some q ∧ rewind x v.cache q = cached v := by
  intro v mv
  have m : v.cache ∈ x.all.map Loc.cache := List.mem_map_of_mem mv
  have key : v.cache ∈ x.bodyIds := by simp [Data.bodyIds,Data.ids,m]
  have unique : x.bodyIds.Nodup := (List.nodup_cons.mp nd).2
  have off : v.cache ∉ x.all.map Loc.addr := by
    have uniq := unique
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at uniq
    exact fun n => uniq.1.1.1.2.2 _ n _ m rfl
  rw [sewn_read rim nd live key off]
  have vac := vacant v mv
  have mem := mv
  rw [replay.data.projection.all] at mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  rw [replay.data.projection.cache _ mw,replay.full_cache actual edit old mw]
  obtain ⟨d,md⟩ := Ticket.locate mw
  obtain ⟨r,lk,lo,back⟩ := cache_fields job md
  obtain ⟨_,r₇,zero⟩ := Vacant.after_front actual free edit mw
  obtain ⟨_,r₉,blank⟩ := Spare.after_front actual edit mw
  cases Option.some.inj (lk.symm.trans r₇)
  cases Option.some.inj (lk.symm.trans r₉)
  exact ⟨r,lk,plain_cache unique mem vac lo back zero blank⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

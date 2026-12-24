module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexInventory
import Mathlib.Tactic

/-! The incident records still point to the same rows after shortening and hull repair. -/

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

theorem core_keys (a' : Body q c) (D : Directory) (name : Name) :
    (a'.sewn D name).keys = a'.core.keys := by
  rw [sewn,Hull.Window.heap,updField_keys,Hull.domain]

theorem core_read (a' : Body q c) (m : i ∈ a'.core) :
    a'.core.lookup i = a'.dst.lookup i := by
  obtain ⟨_,sp,_⟩ := a'.tape
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
  exact lk.trans (sp.read lk).symm

theorem outside_rim {win : Hull.Window} {data : TieBookWrapper.Data} {ps : List Point}
    (hull : x.hull ⊆ x.all) (trace : IndexedHull.Interval win data ps x)
    {i : ℕ} (other : i ≠ win.root) (off : i ∉ x.all.map Loc.addr) :
    win.AwayFrom data ps i := by
  obtain ⟨l,r,eq⟩ := trace
  have no : i ∉ x.hull.map Loc.addr := fun m => off (List.map_subset _ hull m)
  rw [eq] at no
  simp only [List.mem_append,List.mem_cons,not_or] at no
  refine ⟨other,?_⟩
  intro e m
  have a : e.1 ∈ (win.edges data ps).map Prod.fst := List.mem_map_of_mem m
  have b : e.2 ∈ (win.edges data ps).map Prod.snd := List.mem_map_of_mem m
  rw [Hull.Window.edges,(Hull.ends ..).1] at a
  rw [Hull.Window.edges,(Hull.ends ..).2] at b
  constructor
  · rintro rfl
    exact (List.mem_cons.mp a).elim no.2.1 no.2.2.1
  rintro rfl
  exact (List.mem_append.mp b).elim no.2.2.1 (fun m => no.2.2.2.1 (List.mem_singleton.mp m))


open DisjointCoreCreate.Incident (Read)
private theorem sixth {M : Layout} {P : ℕ → Prop} {l : Segment} {j : Fin 10} {us}
    (a : Audit M P l h j us) (off : j ≠ 6) {i : ℕ} {w : Word}
    (m : ¬ M.mutable i) (run : Read h i 6 w) : Read ((replaces l us).result j h) i 6 w := by
  let g := Reindex.apply h us
  let k := Anchor.applyAll g (Anchor.batch l.fresh)
  have x : Hull.Field k i 6 w := Anchor.read ((a.only.keeps h).read m run)
    (Anchor.preserve g (Anchor.batch l.fresh)) (by decide)
  have poke {q : Heap} {o : Option ℕ} {f : Fin 10} {v}
      (r : Hull.Field q i 6 w) (ne : f ≠ 6) : Hull.Field (updField q o f v) i 6 w := by
    cases o
    · exact r
    exact r.keep (.inr ne.symm)
  unfold Segment.result Ends.patch
  exact poke (poke (poke (poke (poke x (by decide)) (by decide)) (by decide))
    (by decide)) off


private theorem through_tip {st : Tip.Scratch} (step : Stationary.Tried job d g st)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mem : i ∈ job.data.all.map Loc.addr) (read : Hull.Field g i 6 word) :
    Hull.Field st.heap i 6 word := by
  rcases step.changes with same|⟨c,mc,x,_,eq⟩
  · rwa [same]
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨sd,m⟩ := Ticket.locate mv
  have off (z) (mz : z ∈ c.ids) : v.addr ≠ z := by
    intro hit
    exact (locator_off (surviving_shadow actual edit b) m (List.Subset.refl _)).1
      (List.mem_flatMap.mpr ⟨_,mc,hit.symm ▸ mz⟩)
  rw [eq]
  apply Hull.Field.keep _ (.inr (by decide))
  apply Hull.Field.keep _ (.inl (off _ List.mem_cons_self))
  obtain ⟨_,rd,p⟩ := read
  exact ⟨_,(Finmap.lookup_insert_of_ne _ (off (tip d c).cache
    (by cases d <;> simp [Cut.ids,tip]))).trans rd,p⟩



variable {lost : List ℕ}

theorem table_on_core (a' : Body q c)
    (cover : a'.core.keys = (x.liveIds c.plan.hull.root tab).toFinset)
    (mv : v ∈ x.all) : (tab v).addr ∈ a'.core ∧ v.addr ∈ a'.core := by
  rw [←Finmap.mem_keys,←Finmap.mem_keys,cover,List.mem_toFinset,List.mem_toFinset]
  exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f:=fun u => (tab u).addr) mv),
    List.mem_append_left _ (by simp [Data.ids,List.mem_map_of_mem (f:=Loc.addr) mv])⟩

theorem Replayed.table_link (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (live : v.addr ∈ a'.core)
    (mv : v ∈ x.all) (D : Directory) (name : Name) :
    Hull.Field (a'.sewn D name) v.addr 6 (.ptr (a'.installedTable tags v).addr) := by
  have pin := replay.context.pins.origin v mv
  obtain ⟨us,vs,done,e⟩ := replay.written
  have one : Hull.Field a'.join.t.heap v.addr 6 (.ptr (a'.newTab tags v).addr) := by
    rw [e]
    exact sixth done.east (by decide) pin.stable
      (sixth done.west (by decide) pin.stable pin.ptr)
  have mem : v.addr ∈ job.data.all.map Loc.addr := by
    rw [replay.data.projection.all] at mv
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mv
    exact List.mem_map.mpr ⟨_,mz,(replay.data.projection.addr _ mz).symm⟩
  obtain ⟨_,_,lo,hi,eq⟩ := a'.shorten actual edit old
  have step := through_tip hi actual edit mem (through_tip lo actual edit mem one)
  have dst : Hull.Field a'.core v.addr 6 (.ptr (a'.newTab tags v).addr) := by
    unfold Hull.Field
    rw [a'.core_read live,eq,detached]
    split
    · exact Hull.Field.keep (Hull.Field.keep step (.inr (by decide))) (.inr (by decide))
    exact step
  rw [sewn,Hull.Window.heap,installed_addr]
  exact Hull.Field.keep (dst.sew fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩) (.inr (by decide))

theorem Replayed.table_read (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (nd : (x.liveIds c.plan.hull.root (a'.installedTable tags)).Nodup)
    (live : (a'.installedTable tags v).addr ∈ a'.core) (mv : v ∈ x.all) :
    (a'.sewn D name).lookup (a'.installedTable tags v).addr =
      some (incidentRow (a'.installedTable tags v)) := by
  let i := (a'.installedTable tags v).addr
  have free : i ∉ x.ids c.win.root := fun n => (List.nodup_append.mp nd).2.2 _ n _
    (List.mem_map_of_mem (f:=fun u => (a'.installedTable tags u).addr) mv) rfl
  have halo := outside_rim (win:=c.win) rim.1 rim.2.2.2.1
    (show i ≠ c.win.root by intro e; exact free (e ▸ List.mem_cons_self))
    (fun m => free (by simp [Data.ids,m]))
  have keep := Hull.unaffected (h:=a'.core) halo
  rw [Hull.Window.body,Finmap.lookup_erase_ne halo.1] at keep
  have skip (d : Bool) : i ∉ limbs job d := by
    have pr := replay.data.projection
    rw [pr.all] at mv
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
    rw [show i = (a'.newTab tags (DisjointCoreCreate.Relabel.loc tags q)).addr from rfl,newTab,pr.mapped_eq _ mq]
    exact fun m => table_away actual edit a'.loc m _ mq rfl
  have diff (fl : flip = true) : i ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    obtain ⟨d,n⟩ := side_of_all mq
    rw [←e]
    intro eq
    exact skip d (limb_loc n (eq ▸ List.mem_cons_self))
  obtain ⟨l,r,lo,hi,eq⟩ := a'.shorten actual edit old
  refine keep.trans ((a'.core_read live).trans ?_)
  change a'.dst.lookup i = _
  rw [eq,detached_off diff,hi.framed (skip _),lo.framed (skip _)]
  exact replay.installed actual edit mv

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

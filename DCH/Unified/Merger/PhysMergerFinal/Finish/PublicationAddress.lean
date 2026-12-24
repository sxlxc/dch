module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationMount
import Mathlib.Tactic

/-! The index-table pointers in the installed graph agree with the table used for the two indexing passes. -/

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


variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}
open IndexedHull (before_poke)
open DisjointCoreCreate.Incident (Read)
open SpineCore.Init.Ends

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

private theorem through_tip {d : Bool} {g : Heap} {st : Tip.Scratch}
    (run : Stationary.Tried job d g st) {i n : ℕ}
    (lk : Hull.Field st.heap i 6 (.ptr n)) : Hull.Field g i 6 (.ptr n) := by
  rcases run.changes with e|⟨cut,_,v,_,e⟩
  · rwa [e] at lk
  rw [e] at lk
  obtain ⟨r,rw',val⟩ := before_poke (before_poke lk (by decide))
    (by cases d <;> decide)
  by_cases eq : i = (tip d cut).cache
  · rw [eq,Finmap.lookup_insert] at rw'
    cases rw'
    cases val
  rw [Finmap.lookup_insert_of_ne _ eq] at rw'
  exact ⟨_,rw',val⟩

variable {a'}


structure FrameRows (x : Data) (root : ℕ) (base : Heap) : Prop where
  lanes : ∀ d, Lane x base d
  unique : (x.ids root).Nodup
  cover : base.keys = (x.ids root).toFinset
  hull : x.hull ⊆ x.all

theorem FrameRows.of_graph (a : Graph x root base) : FrameRows x root base :=
  ⟨a.lanes,a.unique,a.cover,a.hull⟩

theorem FrameRows.read (a : FrameRows x root base) {v : Loc} (m : v ∈ x.all) :
    ∃ r, base.lookup v.addr = some r := by
  suffices v.addr ∈ base from Finmap.mem_iff.mp this
  rw [← Finmap.mem_keys,a.cover,List.mem_toFinset]
  have n : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem m
  simp [Data.ids,n]

theorem Replayed.addresses_frame (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : FrameRows x c.plan.hull.root base)
    (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)) :
    ∀ v ∈ x.all, (tab v).addr = (a'.newTab tags v).addr := by
  intro v mv
  have pin := replay.context.pins.origin v mv
  obtain ⟨us,vs,done,e⟩ := replay.written
  have one : Hull.Field a'.join.t.heap v.addr 6 (.ptr (a'.newTab tags v).addr) := by
    rw [e]
    exact sixth done.east (by decide) pin.stable
      (sixth done.west (by decide) pin.stable pin.ptr)
  have two : Hull.Field a'.join.t.heap v.addr 6 (.ptr (tab v).addr) := by
    obtain ⟨r,lk⟩ := graph.read mv
    have get : Hull.Field placed v.addr 6 (.ptr (tab v).addr) :=
      ⟨_,layout.loc v (List.mem_toFinset.mpr mv) _ lk,by simp [pinned]⟩
    obtain ⟨z,hz,val⟩ := ready.at_commit get (Or.inr ⟨by decide,by simp⟩) (by intro e; contradiction)
    obtain ⟨_,sp,_⟩ := a'.tape
    have dst : Hull.Field a'.dst v.addr 6 (.ptr (tab v).addr) := ⟨_,sp.read hz,val⟩
    obtain ⟨l,r,lo,hi,eq⟩ := a'.shorten actual edit old
    refine through_tip lo (through_tip hi ?_)
    rw [eq,detached] at dst
    split at dst
    · exact before_poke (before_poke dst (by decide)) (by decide)
    exact dst
  obtain ⟨_,rd,a⟩ := one
  obtain ⟨_,lk,b⟩ := two
  cases Option.some.inj (rd.symm.trans lk)
  exact Word.ptr.inj (b.symm.trans a)

theorem Replayed.addresses (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : Graph x c.plan.hull.root base)
    (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)) :
    ∀ v ∈ x.all, (tab v).addr = (a'.newTab tags v).addr :=
  replay.addresses_frame actual edit old (.of_graph graph) layout ready

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

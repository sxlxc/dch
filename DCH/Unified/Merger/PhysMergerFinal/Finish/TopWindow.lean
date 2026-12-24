module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopJoin
import Mathlib.Tactic

/-! The edited hull leaves its padded first node in place and the sewing pass never writes the root. -/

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


open TieBookWrapper (Row)
variable {i : ℕ} {es : List Hull.Edge}

theorem sew_misses (off : ∀ e ∈ es, i ≠ e.1 ∧ i ≠ e.2) :
    (Hull.sew g es).lookup i = g.lookup i := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨l,k⟩ := off e List.mem_cons_self
    exact (ih (g:=Hull.stitch g e) (fun _ m => off _ (.tail _ m))).trans (by
      rw [Hull.stitch,updField_lookup_ne _ _ (by simpa using Ne.symm k),
        updField_lookup_ne _ _ (by simpa using Ne.symm l)])

theorem sew_top (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (off : c.win.root ∉ x.bodyIds) (lk : g.lookup c.win.root = some row) :
    (c.win.heap (values D J G name) (delivered I J p) g).lookup c.win.root =
      some (Function.update row 8 (front (x.hull.map Loc.addr))) := by
  have head : c.win.head = front (x.hull.map Loc.addr) := by
    obtain ⟨l,_,before,after⟩ := rim.2.2.1
    rw [c.read.top,before,after]
    cases l
    · have stop := c.read.stop
      rw [c.read.top,before] at stop
      exact (stop rfl).elim
    rfl
  rw [Hull.Window.heap,head]
  apply updField_lookup_self
  refine (sew_misses ?_).trans lk
  have no : c.win.root ∉ x.hull.map Loc.addr := fun m => off
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.map_subset _ rim.1 m)))))
  obtain ⟨l,r,eq⟩ := rim.2.2.2.1
  rw [eq] at no
  simp only [List.mem_append,List.mem_cons,not_or] at no
  intro e m
  have left := List.mem_map_of_mem (f:=Prod.fst) m
  have right := List.mem_map_of_mem (f:=Prod.snd) m
  rw [Hull.Window.edges,(Hull.ends ..).1] at left
  rw [Hull.Window.edges,(Hull.ends ..).2] at right
  constructor
  · intro eq
    rw [←eq] at left
    exact (List.mem_cons.mp left).elim no.2.1 no.2.2.1
  intro eq
  rw [←eq] at right
  exact (List.mem_append.mp right).elim no.2.2.1 (fun e => no.2.2.2.1 (List.mem_singleton.mp e))

theorem lane_head (job : Work root I J K G u b flip p xs h f src out) (d)
    (f : Loc → ℕ) : front ((job.data.lane d).map f) = front ((job.x.lane d).map f) := by
  by_cases eq : d = b
  · subst d
    obtain ⟨pre,tail,before,after⟩ := job.post.model.span
    rw [before,after]
    cases pre <;> rfl
  have e : d = !b := by cases b <;> cases d <;> simp_all
  rw [e,job.post.model.other]
end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

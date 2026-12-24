module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinRim
import Mathlib.Tactic

/-! Trace each nonempty pin after publication to its originating vertex and cell in the former archive. -/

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

theorem transient (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) : Hull.Field job.ext v.cache 8 .nil ∨
    PinCourse.Combines job.x h job.a.pivot flip job.ext v := by
  obtain ⟨raw,_,audit,lanes,_⟩ := actual
  obtain ⟨d,md⟩ := Ticket.locate mv
  rw [lanes] at md
  exact PinCourse.exterior audit edit md

theorem wiped {vs : List Loc} (lk : (Wipe.wipe g vs).lookup v.cache = some row)
    (ne : row 8 ≠ .nil) : v.cache ∉ vs.map Loc.cache := by
  induction vs generalizing g with
  | nil => simp
  | cons w vs ih =>
    change (Wipe.wipe (updField g (some w.cache) 8 .nil) vs).lookup _ = _ at lk
    have other := ih lk
    rw [Wipe.off other] at lk
    simp only [List.map_cons,List.mem_cons,not_or]
    refine ⟨?_,other⟩
    intro eq
    rw [←eq] at lk
    cases rd : g.lookup v.cache with
    | none => simp [updField,rd] at lk
    | some old =>
      rw [updField_lookup_self _ _ rd] at lk
      cases Option.some.inj lk
      exact ne (Function.update_self ..)

theorem Replayed.old_pin (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (mv : v ∈ x.all)
    (lk : (w.clean (a'.sewn D name)).lookup v.cache = some row) (ne : row 8 ≠ .nil) :
    v ∉ w.touched ∧ ∃ z ∈ job.x.all, (z ≠ job.a.pivot ∨ flip = true) ∧ z.cache = v.cache ∧ Hull.Field h z.cache 8 (row 8) := by
  have away := wiped lk ne
  refine ⟨fun m => away (List.mem_map_of_mem m),?_⟩
  rw [Window.clean,Wipe.off away] at lk
  have step := replay.data.projection
  rw [step.all] at mv
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
  rw [step.cache _ mq] at lk ⊢
  have back {value} (rd : Hull.Field job.ext q.cache 8 value) : row 8 = value := by
    obtain ⟨_,read,eq⟩ := replay.sewn_cache actual edit old raw rim mq rd
    cases Option.some.inj (read.symm.trans lk)
    exact eq
  rcases transient actual edit mq with fresh|⟨z,mz,cache,living,same⟩
  · exact (ne (back fresh)).elim
  obtain ⟨d,m⟩ := Ticket.locate mq
  obtain ⟨_,read,_⟩ := cache_fields job m
  obtain ⟨_,rd,q8⟩ := same _ read
  exact ⟨_,mz,living.imp And.right And.left,cache,_,rd,(back ⟨_,read,q8⟩).symm⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

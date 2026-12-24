module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinLive
import Mathlib.Tactic

/-! The installed incident table can be decoded directly from its ten pointer fields, including all fresh hit slots. -/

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
open PinCourse (Pointer)

def asAddress : Word → Option ℕ
  | .ptr i => some i
  | _ => none

private theorem encode {w : Word} (m : Pointer w) : optPtr (asAddress w) = w := by
  rcases m with rfl|⟨i,rfl⟩ <;> rfl

def parse (i : ℕ) (r : Row) : IncidentRec :=
  ⟨i,asAddress (r 0),asAddress (r 1),asAddress (r 2),asAddress (r 3),
    asAddress (r 4),asAddress (r 5),fun j => asAddress (r (Fin.natAdd 6 j))⟩

private theorem valid (i : ℕ) (r : Row) (m : ∀ j, Pointer (r j)) : incidentRow (parse i r) = r := by
  funext j
  have p := encode (m j)
  fin_cases j <;> exact p

private theorem all_pointers (x : IncidentRec) (j : Fin 10) : Pointer (incidentRow x j) := by
  have ok : ∀ s : Option ℕ, Pointer (optPtr s) := by
    rintro (_|i)
    · exact .inl rfl
    exact .inr ⟨_,rfl⟩
  fin_cases j <;> first | exact ok x.contactLeft | exact ok x.contactRight |
    exact ok x.sourceLeft | exact ok x.sourceRight | exact ok x.originLeftSite |
    exact ok x.originRightSite | exact ok (x.hitSites 0) | exact ok (x.hitSites 1) |
    exact ok (x.hitSites 2) | exact ok (x.hitSites 3)

private theorem valid_apply {i : ℕ} {r : Row} {h : Heap} (us : List Reindex.Update)
    (read : h.lookup i = some r) (ok : ∀ j, Pointer (r j)) :
    ∃ s, (Reindex.apply h us).lookup i = some s ∧ ∀ j, Pointer (s j) := by
  induction us generalizing h r with
  | nil => exact ⟨_,read,ok⟩
  | cons x xs ih =>
    change ∃ s, (Reindex.apply (updField h (some x.row) x.field (.ptr x.site)) xs).lookup i = some s ∧ _
    by_cases eq : x.row = i
    · rw [eq]
      apply ih (updField_lookup_self _ _ read)
      intro j
      by_cases same : j = x.field
      · rw [same,Function.update_self];exact .inr ⟨_,rfl⟩
      rw [Function.update_of_ne same];exact ok j
    exact ih ((updField_lookup_ne _ _ (mt Option.some.inj eq)).trans read) ok

def installedTable (a' : Body q c) (tags : Links) : IncidentTable :=
  fun v =>
    let i := (a'.newTab tags v).addr
    parse i ((a'.join.t.heap.lookup i).getD fun _ => .nil)

theorem installed_addr : (a'.installedTable tags v).addr = (a'.newTab tags v).addr := rfl

theorem Replayed.installed (replay : a'.Replayed x tags) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ x.all) :
    a'.join.t.heap.lookup (a'.newTab tags v).addr = some (incidentRow (a'.installedTable tags v)) := by
  obtain ⟨us,vs,done,e⟩ := replay.written
  have m := (replay.context.pins.origin _ mv).active
  obtain ⟨t,post⟩ := a'.ledger actual edit
  rw [replay.data.projection.all] at mv
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mv
  let u := DisjointCoreCreate.Relabel.loc tags z
  have rd : a'.run.base.lookup (a'.newTab tags u).addr =
      some (incidentRow (DisjointCoreBack.assigned t c.plan.jobs a'.ids z)) := by
    unfold u
    rw [newTab,replay.data.projection.mapped_eq _ mz,
      (ptr_of_located a'.loc mz).eq (ptr_of_located post.loc mz)]
    exact post.now z mz
  obtain ⟨newRow,rd',same⟩ := a'.run.wash.edit.read _ _ rd
  have remains (j) : Pointer (newRow j) := by
    rw [same]
    split
    · exact .inl rfl
    exact all_pointers _ _
  obtain ⟨_,lk,ptr⟩ := valid_apply us rd' remains
  obtain ⟨r,read,ok⟩ := valid_apply vs ((done.west.index _ m).trans lk) ptr
  have found : a'.join.t.heap.lookup (a'.newTab tags u).addr = some r := by
    rw [e]
    exact (done.east.index _ m).trans read
  change a'.join.t.heap.lookup (a'.newTab tags u).addr = some (incidentRow (a'.installedTable tags u))
  rw [installedTable,found,Option.getD_some,valid _ _ ok]

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

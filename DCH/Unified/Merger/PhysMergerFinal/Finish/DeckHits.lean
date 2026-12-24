module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckIndexed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexHits
import Mathlib.Tactic

/-! A refreshed hit list faithfully encodes every occupied slot of a surviving shortcut. -/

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


open Retiring
variable {z t : Cut}

private theorem member {j : Fin 4} {u : Fin 4 → Fin 10} (h : row (u j) ≠ .nil) :
    row (u j) ∈ Indexing.four u row := by
  fin_cases j <;> simp [Indexing.four,Indexing.cell] <;> tauto

theorem Replayed.indexed_hits (replay : a'.Replayed x tags)
    (view : DeckView a' x) (mc : z ∈ x.cuts d) (read : a'.join.t.heap.lookup z.addr = some row)
    (j : Fin 4) : row (cutFields j) = optPtr (z.hitSites j) := by
  let M := Indexing.layout x (a'.newTab tags)
  have m : z.addr ∈ (x.cuts false ++ x.cuts true).map Cut.addr :=
    List.mem_map_of_mem (Cut.both mc)
  have hit : M.cut z.addr = true := decide_eq_true m
  obtain ⟨us,vs,done,eq⟩ := replay.written
  have total := replay.requests.total (s:=.inr z) (d:=d)
    (by simpa [HitBalance.slots] using mc)
  have perm := (done.hits (i:=z.addr) (.inl m)).trans total
  have slot : z.hitSites j = Outlook.pointer (row (cutFields j)) := by
    rw [view d] at mc
    rw [Outlook.remaining_word mc read]
    fin_cases j <;> rfl
  rw [slot]
  by_cases nil : row (cutFields j) = .nil
  · rw [nil];rfl
  have active : row (cutFields j) ∈ Indexing.busy M a'.join.t.heap z.addr := by
    simpa [Indexing.busy,Indexing.fields,read,hit] using member nil
  rw [eq] at active
  obtain ⟨_,_,ptr⟩ := List.mem_map.mp (perm.subset active)
  rw [←ptr];rfl

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

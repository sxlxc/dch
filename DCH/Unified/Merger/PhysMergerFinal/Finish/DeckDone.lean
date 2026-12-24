module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RestoredRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckMask
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneCells
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneTagged
import Mathlib.Tactic

/-! The restored ordered deck represents exactly the clipped shortcuts and their point copies. -/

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

def Verified (h : Heap) (cs : List Cut) := ∀ i (hi : i < cs.length),
    let c := cs[i]
    h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    h.lookup c.right.cache = some (cutPointRow c.right.point) ∧
    h.lookup c.addr = some (cutRow c (prev (cs.map Cut.addr) i)
      (DisjointCore.next (cs.map Cut.addr) i))

theorem Replayed.verified (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (view : DeckView a' x) (d : Bool) :
    Verified (GraphRows.body x (a'.restored x D name)) (x.cuts d) := by
  intro i hi
  have mc : (x.cuts d)[i] ∈ x.cuts d := List.getElem_mem hi
  obtain ⟨_,s,shape,hits⟩ := replay.revised actual edit view old mc
  have nd := raw.unique_body
  have restore (j : ℕ) (mi : j ∈ (x.cuts d)[i].ids) :
      (a'.restored x D name).lookup j = a'.dst.lookup j := by
    obtain ⟨off,_,_,key⟩ := cut_ne_lane nd mc mi
    exact (GraphRows.canonical_off off).trans (sewn_read rim raw.unique
      (fun _ k => raw.live (List.mem_cons_of_mem _ k)) key off)
  have out := recover_deck nd mc (s.keep restore) shape hits
  have nodup : ((x.cuts d).map Cut.addr).Nodup :=
    ((Cut.addr_sub _).nodup (deck_unique nd)).sublist (by
      cases d
      · exact (List.sublist_append_left ..).map _
      exact (List.sublist_append_right ..).map _)
  have pos := nodup.idxOf_getElem i (by simpa using hi)
  rw [List.getElem_map] at pos
  have m : (x.cuts d)[i].addr ∈ (x.cuts d).map Cut.addr := List.mem_map_of_mem mc
  rw [IndexedHull.prior,IndexedHull.afterWord,ite_eq_left m,ite_eq_left m,pos] at out
  exact out

theorem Verified.chain {cs : List Cut} (a : Verified g cs) :
    SymbolicCreate.SymShortcutList g (front (cs.map Cut.addr))
      (cs.map Cut.symbolic) (cs.map Cut.addr) := by
  have records : ∀ i (hi : i < cs.length),
      let c := cs[i]
      g.lookup c.left.cache = some (cutPointRow c.left.point) ∧
      g.lookup c.right.cache = some (cutPointRow c.right.point) ∧
      ∃ w, g.lookup c.addr = some (cutRow c w (DisjointCore.next (cs.map Cut.addr) i)) := by
    intro i hi
    obtain ⟨l,r,h⟩ := a i hi
    exact ⟨l,r,_,h⟩
  clear a
  induction cs with
  | nil => exact ⟨rfl,trivial⟩
  | cons c cs ih =>
    obtain ⟨l,r,w,h⟩ := records 0 (by simp)
    have eq : DisjointCore.next ((c::cs).map Cut.addr) 0 =
        Arena.front (cs.map Cut.addr) .nil := by cases cs <;> rfl
    refine ⟨rfl,⟨_,c.left.cache,c.right.cache,h,rfl,rfl,eq,Cut.tagged l,Cut.tagged r⟩,
      (ih ?_).2⟩
    intro i hi
    exact records (i+1) (by simpa using hi)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

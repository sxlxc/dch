module
public import DCH.Unified.Merger.DisjointCoreWindow.DirectTree
public import DCH.Unified.Merger.DisjointCoreWindow.CursorOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath

open PacketSite
open Cursor (keys)
open WindowQueue (Rows)

def openDirectPacketRoutine (side : Bool) : Routine R_win 10 := (directTree side).bank spare

variable {s : Store R_win 10} {z : SiteData} {h f : Heap}
  {vs opposite : List Loc} {r : ℝ} {w : Word} {side : Bool} {zs : List SiteData}

theorem openDirectPacketRoutine_runs
    (input : BuildInput (windowBank s) z h f w vs opposite r) (side : Bool) :
    ∃ t work, (openDirectPacketRoutine side).Runs s t work (s.size+2*vs.length+1) ∧
      t.reg (win 4) = w ∧ Built t.heap z h f w vs opposite r side work ∧
      work ≤ (treeRate+112)*(1+vs.length) := by
  obtain ⟨y,work,run,next,built⟩ := directTree_runs input side
  have call := (directTree side).bank_runs (s.extra (R:=124) (K:=spare)) run
  rw [show (windowBank s).extend (s.extra (R:=124) (K:=spare)) = s from Store.extend_base _] at call
  refine ⟨_,work,call,?_,built,?_⟩
  · simpa [Store.extend,win] using next
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,paid⟩ := built.result
  rw [Nat.add_mul] at paid ⊢
  omega

/-- Opening the front of a linked queue preserves every later site, including
the next link and both boundary rows of each remaining header. -/
theorem openDirectPacketHead_runs
    (input : BuildInput (windowBank s) z h f (front (zs.map SiteData.addr)) vs opposite r)
    (tail : Rows h zs) (nd : ((z::zs).flatMap keys).Nodup) (side : Bool) :
    ∃ t work, (openDirectPacketRoutine side).Runs s t work (s.size+2*vs.length+1) ∧
      t.reg (win 4) = front (zs.map SiteData.addr) ∧
      Built t.heap z h f (front (zs.map SiteData.addr)) vs opposite r side work ∧
      Rows t.heap zs ∧ work ≤ (treeRate+112)*(1+vs.length) := by
  obtain ⟨t,work,run,next,built,fee⟩ := openDirectPacketRoutine_runs input side
  obtain ⟨_,_,_,g,_,_,_,_,_,_,_,_,part,_,_,_,_,away,_⟩ := built.result
  rw [List.flatMap_cons] at nd
  have dis := (List.nodup_append.mp nd).2.2
  refine ⟨t,work,run,next,built,Cursor.moveRows tail ?_,fee⟩
  intro i m
  have eq := away _ (fun e => dis _ e _ m rfl)
  have live : i ∈ h := by
    obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp m
    clear * - tail mv hit
    induction zs with
    | nil => simp at mv
    | cons a more ih =>
      obtain ⟨⟨_,_,site,lo,hi⟩,rest⟩ := tail
      rcases List.mem_cons.mp mv with e|e
      · subst v
        simp [keys] at hit
        rcases hit with rfl|rfl|rfl <;> exact Finmap.mem_of_lookup_eq_some (by assumption)
      exact ih rest e
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp live
  exact (part.read (eq.trans lk)).trans lk.symm


end DCH.Unified.Merger.DisjointCoreWindow

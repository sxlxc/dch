module
public import DCH.Unified.Merger.SpineFront.OwnerBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Crossing ArchivePath Extract CutList
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s : FrontMem} {D : Directory}

def indexedEdit (flip : Bool) :=
  Routine.seq (arg 19) takeSnapshot ((guardedEditRoutine flip).bank 124)

def frontPeak (I : Inputs) (xs : List Point) (f : Heap) :=
  C_spine * volume I + 4 * (1 + xs.length) + f.keys.card

theorem indexedEdit_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuardsAt x root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr (u p))
    (top : s.reg (arg 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t owned ext data a lo hi rows l r u' vs,
      (indexedEdit flip).Runs s t (69 + guardTime flip xs) (frontPeak I xs f) ∧
      GuardedEdit root I J K G u u' b flip p xs h f (frontBase s) (frontBase t)
        owned ext x data a lo hi rows l r vs ∧
      Snapshot x lo a.pivot hi root (extraState t).reg ∧
      ∃ base g tab, ViewGraph x root base g tab ∧ SpineOverlay x g h ∧
        (extraState t).reg 9 = .ptr (tab a.pivot).addr ∧ (extraState t).reg 4 = .ptr a.pivot.cache := by
  obtain ⟨y,owned,ext,data,a,lo,hi,rows,l,r,u',vs,go,out,_⟩ :=
    guardedEdit_runs_at (s:=frontBase s) at_ edit guards sp ptr top dir pkt
  obtain ⟨_,_,post,_⟩ := out.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨v,first,eq,cache,idx,snap⟩ := takeSnapshot_runs live ov post.logical post.near sp
    (by rw [post.pivot];exact ptr) top
  rw [←eq] at go
  let extra := v.extra (R:=140+R_win) (K:=124)
  have run := (guardedEditRoutine flip).bank_runs extra go
  rw [show (frontBase v).extend extra = v from Store.extend_base _] at run
  have peak : s.size ≤ frontPeak I xs f := by
    rw [Store.size,sp.size,frontPeak]
    exact Nat.add_le_add_right (at_.live_space.trans (Nat.le_add_right ..)) _
  refine ⟨y.extend extra,owned,ext,data,a,lo,hi,rows,l,r,u',vs,(Routine.seq_runs (arg 19) first run).mono
    le_rfl (max_le peak le_rfl),?_,?_,_,_,_,live,ov,?_⟩
  · rw [show frontBase (y.extend extra) = y from Store.base_extend ..];exact out
  · rw [extra_extend];exact snap
  rw [extra_extend];exact ⟨idx,cache⟩

theorem indexedEdit_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr (u p))
    (top : s.reg (arg 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t owned ext x data a lo hi rows l r u' vs,
      (indexedEdit flip).Runs s t (69 + guardTime flip xs) (frontPeak I xs f) ∧
      GuardedEdit root I J K G u u' b flip p xs h f (frontBase s) (frontBase t)
        owned ext x data a lo hi rows l r vs ∧
      Snapshot x lo a.pivot hi root (extraState t).reg ∧
      ∃ base g tab, ViewGraph x root base g tab ∧ SpineOverlay x g h ∧
        (extraState t).reg 9 = .ptr (tab a.pivot).addr ∧ (extraState t).reg 4 = .ptr a.pivot.cache := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,owned,ext,rest⟩ := indexedEdit_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  exact ⟨t,owned,ext,x,rest⟩

end DCH.Unified.Merger.SpineFront

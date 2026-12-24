module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateTop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open Fusion
variable {zs : List SiteData} {base : Heap} {side : Bool} {lane : List Loc}

theorem candidate_frame (stack : Pushed side base .nil s'.heap (zs ++ [z]))
    (pos : s'.reg (port 0) = .ptr z.addr)
    (flags : saved s' (arg 1) = z.flags ∧ saved s' (arg 4) = {z with closed := false}.flags)
    (reads : Access.Reads base lane z) (diff : z.lo.addr ≠ z.hi.addr)
    (pop : Dispatch.Popped (Phase.ready s' (Fusion.top zs .nil)) t z .nil .nil
      (bracketL z.lo) (bracketR z.hi) (Fusion.top zs .nil)) :
    ∃ g, Access.Frame t lane z .nil .nil (bracketL z.lo) (bracketR z.hi) (Fusion.top zs .nil) g ∧
      Seed.Contains base g ∧ (∀ i, Fusion.top zs .nil = .ptr i → i ∈ g.erase z.addr) ∧
      BracketPaths (g.erase z.addr) z.lo z.hi := by
  obtain ⟨before,prior,heap,sep,fresh,lo,hi,paths⟩ := pushed_last stack
  have tree := stack.rows.1 z (by simp)
  have header : s'.heap.lookup z.addr = some (heldRow z (Fusion.top zs .nil)) := by
    rw [heap];exact Finmap.lookup_insert _
  have prep := Phase.prepare_runs pos header
  have keep (i : Fin 10) (a : i ≠ 0) (b : i ≠ 8) (d : i ≠ 9) :
      saved t (arg i) = saved s' (arg i) := by
    rw [pop.bank]
    have n0 : slot (arg i) ≠ slot anchor := slots_ne (fun e => a (Fin.ext e))
    have n8 : slot (arg i) ≠ slot (arg 8) := slots_ne (fun e => b (Fin.ext e))
    have n9 : slot (arg i) ≠ slot (arg 9) := slots_ne (fun e => d (Fin.ext e))
    simp only [Phase.ready,reg_saved,Store.put,Function.update_of_ne n0,
      Function.update_of_ne n8,Function.update_of_ne n9]
  let g := before.insert z.addr (heldRow z .nil)
  have off : z.addr ∉ before := fun m => fresh (Finmap.mem_union.mpr (.inr m))
  have sub : Seed.Contains before g := Divide.include_insert off _
  have erase : Seed.Contains before (g.erase z.addr) := by
    intro i row lk
    have ne : i ≠ z.addr := fun e => off (e ▸ Finmap.mem_of_lookup_eq_some lk)
    rw [Finmap.lookup_erase_ne ne]
    exact sub _ _ lk
  have left : z.addr ≠ z.lo.addr := fun e => off (e.symm ▸ Finmap.mem_of_lookup_eq_some lo)
  have right : z.addr ≠ z.hi.addr := fun e => off (e.symm ▸ Finmap.mem_of_lookup_eq_some hi)
  have read : g.lookup z.addr = some (heldRow z .nil) := Finmap.lookup_insert _
  refine ⟨g,⟨(congrFun pop.bank _).trans prep.2.1,?_,
    (keep 4 (by decide) (by decide) (by decide)).trans flags.2,
    (congrFun pop.bank _).trans prep.2.2.2.1,(congrFun pop.bank _).trans prep.2.2.1,?_,
    ⟨⟨_,_,_,_,_,read⟩,⟨_,sub _ _ lo⟩,⟨_,sub _ _ hi⟩,left,right,diff⟩,read,
    reads.mono (fun _ _ lk => erase _ _ (prior.contains _ _ lk)),?_⟩,
    fun _ _ lk => sub _ _ (prior.contains _ _ lk),?_,paths.mono erase⟩
  · rw [keep 1 (by decide) (by decide) (by decide),flags.1]
    simp only [SiteData.flags,tree.closed]
  · rw [pop.heap,show (Phase.ready s' (Fusion.top zs .nil)).heap = s'.heap from rfl,
      heap,Finmap.insert_insert]
    exact swapSplit ((swapSplit (show Split (z.storage ∪ before) z.storage before from
      ⟨rfl,sep⟩)).insert tree.bare _)
  · rw [ite_eq_left tree.closed]
    exact ⟨_,tree.tree⟩
  intro i eq
  have rows : Worklist before zs.reverse := by simpa using prior.rows.2 [] (by simp [Worklist]) rfl
  rw [top_eq] at eq
  cases e : zs.reverse with
  | nil => rw [e] at eq; contradiction
  | cons a as =>
    rw [e] at rows eq
    obtain ⟨⟨_,_,_,_,_,_,lk,_⟩,_⟩ := rows
    cases Word.ptr.inj eq
    exact Finmap.mem_of_lookup_eq_some (erase _ _ lk)


end Refine

end DCH.Unified.Merger.TwoPhaseEngine

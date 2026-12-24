module
public import DCH.Unified.Merger.DisjointCore.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open SymbolicCreate PerturbCmp
variable {a f h : Heap} {w : Word} {ids : List ℕ}

private theorem cells_path {cs : List SymShortcut} (cells : ShortcutCells h h cs ids) :
    Spine 2 h (Arena.front ids .nil) ids := by
  induction cs generalizing ids with
  | nil => cases ids <;> first | rfl | contradiction
  | cons c cs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨r,_,_,lk,_,_,n,_⟩,tail⟩ := cells
      exact ⟨rfl,r,lk,n.symm ▸ ih tail⟩

theorem plain_owns {j : Fin 10} {n : ℕ}
    (keys : a.keys = ids.toFinset) (nd : ids.Nodup) (path : Spine j a w ids) :
    Chain (Fields.empty (n:=n)) j w a := by
  induction ids generalizing w a with
  | nil =>
    have eq : a = ∅ := by
      apply Finmap.ext_lookup
      intro i
      simp [Finmap.lookup_eq_none,← Finmap.mem_keys,keys]
    have e : w = .nil := path
    rw [e,eq];exact .nil
  | cons i ids ih =>
    obtain ⟨rfl,r,lk,tail⟩ := path
    obtain ⟨fr,uniq⟩ := List.nodup_cons.mp nd
    have rest : (a.erase i).keys = ids.toFinset := by
      rw [Finmap.keys_erase,keys,List.toFinset_cons,Finset.erase_insert (by simpa using fr)]
    have gone := ih rest uniq (tail.mono (fun j m => Finmap.lookup_erase_ne (fun e => fr (e ▸ m))))
    have eq : (∅ : Heap) ∪ (a.erase i).insert i r = a := by
      rw [Finmap.empty_union]
      apply Finmap.ext_lookup
      intro l
      by_cases e : l = i
      · subst l;rw [Finmap.lookup_insert,lk]
      rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne e]
    exact eq ▸ Chain.cons (r:=r) (a:=∅) (i:=i) rfl gone (by simp)
      (TieBookWrapper.emptySep _)

theorem cuts_own {cs : List SymShortcut} (list : SymShortcutList h w cs ids)
    (heap : h = a ∪ f) (keys : a.keys = ids.toFinset) (nd : ids.Nodup) :
    rawShortcuts.owns w a := by
  apply plain_owns keys nd
  rw [list.1]
  apply (cells_path list.2).mono
  intro i m
  rw [heap,Finmap.lookup_union_left (show i ∈ a from
    Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m))]

/-- At initialization there are no old shortcut guards to save. The
engine releases its temporary cells and returns only the new cut list. -/
theorem buildCuts_runs (s : Store CreateRegs 10) {vs : List TaggedPoint} {gs : List SymGap}
    {va ga : List ℕ} (e : s.reg cInGuards = .nil) (m : s.reg cInMarkers = .nil)
    (vertices : SymPtList s.heap (s.reg cInVertices) vs va)
    (gaps : SymGapList s.heap (s.reg cInGaps) gs ga) :
    ∃ t a ids, createShortcutsRoutine.Runs s t
      ((vs.length+gs.length+1)*createShortcutsUnitClock) (s.size+vs.length+gs.length) ∧
      t.heap = a ∪ s.heap ∧ a.Disjoint s.heap ∧ a.keys = ids.toFinset ∧ ids.Nodup ∧
      a.keys.card ≤ gs.length ∧ SymShortcutList t.heap (t.reg cOutFresh) (symGapScan gs vs) ids ∧
      rawShortcuts.owns (t.reg cOutFresh) a := by
  obtain ⟨t,old,new,_,ids,go,heap,_,_,sep,_,_,_,nil,keys,nd,_,le,_,list,_⟩ :=
    createShortcutsRoutine_runs s.heap [] [] [] [] vs va gs ga s rfl ⟨e,trivial⟩ ⟨m,trivial⟩ vertices gaps
  have gone : old = ∅ := by
    have zero := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero nil)
    apply Finmap.ext_lookup
    intro i
    simp [Finmap.lookup_eq_none,← Finmap.mem_keys,zero]
  rw [gone,Finmap.empty_union] at heap
  refine ⟨_,_,_,?_,heap,sep,keys,nd,le,list,cuts_own list heap keys nd⟩
  simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using go

end DCH.Unified.Merger.DisjointCore

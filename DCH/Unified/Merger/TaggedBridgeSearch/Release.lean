module

public import DCH.Unified.Merger.TaggedBridgeSearch.Storage
public import DCH.Unified.Merger.FingerTree24Mut.Core
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open FingerTree24Mut (Step)

def cursor (a : ℕ → ℕ) (n i : ℕ) : Word := if i = n then .nil else .ptr (a i)

def intervalKeys (a : ℕ → ℕ) (lo hi : ℕ) := (Finset.Ico lo hi).image a

def releaseOne : Step 16 10 := .seqList [.read 0 4 2, .free 0, .copy 2 0]

/-- Register 1 is the exclusive fence. Each iteration saves the successor
before executing the machine release on the current node. -/
def releaseRange : Routine 16 10 := repeatWhileNeq 0 1 8 (releaseOne.toRoutine 8)

variable {s : Store 16 10} {h : Rows 10} {a : ℕ → ℕ} {tag : ℕ → Word} {A : SymChain}

theorem releaseRange_runs (hc : PtrChainTagged h a tag A)
    {lo hi : ℕ} (ord : lo ≤ hi) (bound : hi ≤ A.length)
    (start : s.reg 0 = cursor a A.length lo) (stop : s.reg 1 = cursor a A.length hi)
    (live : ∀ i, lo ≤ i → i < hi → s.heap.lookup (a i) = h.lookup (a i)) :
    ∃ t, releaseRange.Runs s t (7*(hi-lo)+1) s.size ∧ t.reg 0 = s.reg 1 ∧
      ∀ x, t.heap.lookup x =
        if x ∈ intervalKeys a lo hi then none else s.heap.lookup x := by
  induction ord using Nat.decreasingInduction generalizing s with
  | self =>
    refine ⟨s,?_,start.trans stop.symm,?_⟩
    · simpa [releaseRange] using (whileNeq_done (g:=8) (body:=releaseOne.toRoutine 8)
        (start.trans stop.symm))
    simp [intervalKeys]
  | of_succ i lt ih =>
    have inside : i < A.length := by omega
    have cur : s.reg 0 = .ptr (a i) := by rw [start,cursor,ite_eq_right inside.ne]
    have ne : s.reg 0 ≠ s.reg 1 := by
      rw [cur,stop,cursor]
      split
      · simp
      · rename_i e
        exact fun eq => lt.ne (hc.injective i inside hi (lt_of_le_of_ne bound e) (Word.ptr.inj eq))
    let next := cursor a A.length (i+1)
    let u : Store 16 10 := ⟨((s.put 2 next).put 0 next).reg,s.heap.erase (a i)⟩
    have row := (live i le_rfl lt).trans (hc.nodeRow _ inside)
    have m : a i ∈ s.heap := Finmap.mem_of_lookup_eq_some row
    have ev : releaseOne.exec s = some u := by
      simp +decide [releaseOne,Step.seqList,Step.exec,cur,row,taggedRow,ptrRow,m,
        u,Store.put,next,cursor,SymChain.length]
    have go : (releaseOne.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have save : u.reg 1 = s.reg 1 := by simp +decide [u,Store.put]
    obtain ⟨t,run,last,frame⟩ := ih (s:=u) (by simp [u,Store.put,next]) (save.trans stop)
      (fun j hj hj' => (Finmap.lookup_erase_ne (show a j ≠ a i from fun eq =>
        (show j ≠ i by omega) (hc.injective j (hj'.trans_le bound) i inside eq))).trans
          (live j (by omega) hj'))
    have size := go.output_size
    refine ⟨t,(whileNeq_step ne go run).mono (by omega) (by omega),last.trans save,?_⟩
    intro x
    have splitKeys : x ∈ intervalKeys a i hi ↔ x = a i ∨ x ∈ intervalKeys a (i+1) hi := by
      simp only [intervalKeys,Finset.mem_image,Finset.mem_Ico]
      constructor
      · rintro ⟨j,⟨l,r⟩,rfl⟩
        rcases l.eq_or_lt with rfl|p
        · exact .inl rfl
        exact .inr ⟨j,⟨p,r⟩,rfl⟩
      · rintro (rfl|⟨j,⟨l,r⟩,rfl⟩)
        · exact ⟨i,⟨le_rfl,lt⟩,rfl⟩
        exact ⟨j,⟨by omega,r⟩,rfl⟩
    rw [frame]
    by_cases e : x = a i
    · subst x; simp [splitKeys,u]
    simp [splitKeys,e,u,Finmap.lookup_erase_ne e]

def reclaimRoutine : Routine 16 10 := .seq 8 (rClear 1) releaseRange

theorem ptrChainTagged_reclaim_runs (hc : PtrChainTagged s.heap a tag A)
    (start : s.reg 0 = cursor a A.length 0) :
    ∃ t, reclaimRoutine.Runs s t (7*A.length+3) s.size ∧ t.reg 0 = .nil ∧
      ∀ x, t.heap.lookup x = if x ∈ chainKeys a A.length then none else s.heap.lookup x := by
  let u := s.put 1 .nil
  obtain ⟨t,run,last,frame⟩ := releaseRange_runs (s:=u) hc (Nat.zero_le A.length) le_rfl
    (by simp +decide [u,Store.put,start]) (by simp [u,Store.put,cursor]) (fun _ _ _ => rfl)
  refine ⟨t,(Routine.seq_runs 8 (rClear_runs s 1) run).mono (by omega)
    (by simp [u,Store.put,Store.size]),by simpa [u,Store.put] using last,?_⟩
  simpa [intervalKeys,chainKeys,u,Store.put] using frame

end DCH.Unified.Merger.TaggedBridgeSearch

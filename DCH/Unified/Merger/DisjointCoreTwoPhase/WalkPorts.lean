module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Enqueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
namespace Walk

def load : Splitter.Micro := .seqList [
  .read 0 0 24,.read 0 1 25,.clear 30,.read 0 4 0]

def store : Step R_tp 10 := .seqList [
  .write (slot anchor) 0 (port 24),.write (slot anchor) 1 (port 25),
  .write (slot anchor) 4 (port 0),.write (slot anchor) 9 (slot (arg 8)),
  .copy (slot anchor) (port 0)]

variable {s : State} {p q l r : Word} {z : SiteData}

theorem load_runs (pos : (low s).reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r)) :
    ∃ t, (embed (load.toRoutine 27)).Runs s t 7 s.size ∧ saved t = saved s ∧ t.heap = s.heap ∧
      (low t).reg 0 = z.handle ∧ (low t).reg 24 = p ∧ (low t).reg 25 = q ∧
      t.reg (port 30) = .nil := by
  let u := ((((low s).put 24 p).put 25 q).put 30 .nil).put 0 z.handle
  have lk : (low s).heap.lookup z.addr = _ := head
  have ev : load.exec (low s) = some u := by
    simp +decide [load,Step.seqList,Step.exec,Store.put,pos,lk,u]
    rfl
  obtain ⟨t,go,out,k⟩ := embed_runs (Step.sound _ 27 ev).1
  have heap : (low t).heap = u.heap := congrArg Store.heap out
  refine ⟨t,go,k,heap,?_⟩
  change _ ∧ _ ∧ _ ∧ (low t).reg 30 = .nil
  rw [out];exact ⟨rfl,rfl,rfl,rfl⟩

def trim (z : SiteData) (vs : List Loc) (ks : List ℝ) (root : Word) (n : ℕ) (h : Heap) :=
  {z with inner := vs, keys := ks, handle := root, storage := h, splitterPhi := n}

theorem store_runs (ptr : saved s anchor = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r))
    (vs : List Loc) (ks : List ℝ) (n : ℕ) (h : Heap) :
    let y := trim z vs ks ((low s).reg 0) n h
    ∃ t, (store.toRoutine (port 27)).Runs s t 9 s.size ∧ saved t = saved s ∧
      (low t).reg 0 = .ptr z.addr ∧ t.heap = s.heap.insert z.addr
        (siteRow y ((low s).reg 24) ((low s).reg 25) l r (saved s (arg 8))) := by
  intro y
  let t : State := ⟨(s.put (port 0) (.ptr z.addr)).reg,s.heap.insert z.addr
    (siteRow y ((low s).reg 24) ((low s).reg 25) l r (saved s (arg 8)))⟩
  have row : Function.update (Function.update (Function.update (Function.update
      (siteRow z p q l r) 0 (s.reg (port 24))) 1 (s.reg (port 25))) 4 (s.reg (port 0))) 9
        (s.reg (slot (arg 8))) = siteRow y ((low s).reg 24) ((low s).reg 25) l r
          (saved s (arg 8)) := by funext j;fin_cases j <;> rfl
  change s.reg (slot anchor) = _ at ptr
  have ev : store.exec s = some t := by
    simp [store,Step.seqList,Step.exec,Store.put,ptr,head,row,t]
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl,rfl⟩
  funext j
  exact Function.update_of_ne (apart j 0) _ _

end Walk

end DCH.Unified.Merger.DisjointCoreTwoPhase

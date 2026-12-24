module
public import DCH.Unified.Merger.DisjointCoreCreate.TreeHeader
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open FingerTree24Mut (Item Tree24Model)
open FingerTree24 (parentField)
open Splitter (firstPtr lastPtr values)
open Splitter.ClosedTree (ptr_zero ptr_past)
open FingerTree24SplitJoin (Rep)
open SplitterFast
namespace Payload

variable {s : State} {a f : Heap} {p : ℕ} {es : List (ℝ × Word)}

theorem prepare {root : ℕ} {xs : List Item} (tree : Tree24Model root xs p a)
    (rt : s.reg 0 = .ptr root) (left : s.reg 24 = firstPtr xs) (right : s.reg 25 = lastPtr xs)
    (heap : s.heap = a ∪ f) :
    ∃ t, (SplitterFast.init.toRoutine 27).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      LocalRow a (snap t.reg false) ∧
      Single t.reg (values xs) (CertRefine.SplitterIO.allBoth _) (openPhi (values xs) p) a := by
  obtain ⟨_,seg⟩ := rootSegment tree
  obtain ⟨d,_,_,b⟩ := seg.view
  obtain ⟨x,y,path,l,r⟩ := (Ladder.top b).bottom
  obtain ⟨i,u,li,lk,lu⟩ := l.resolve_left (by simp [Node.w])
  obtain ⟨j,v,rj,rk,rv⟩ := r.resolve_left (by simp [Node.w])
  have lu' : s.heap.lookup i = some u := by rw [heap];exact TieBookWrapper.leftRead lk
  have rv' : s.heap.lookup j = some v := by rw [heap];exact TieBookWrapper.leftRead rk
  let t := (((((s.put 6 (.scalar 0)).put 7 x.w).put 8 y.w).put 9 .nil).put 10 .nil).put 11 .nil
  have ev : SplitterFast.init.exec s = some t := by
    simp +decide [SplitterFast.init,Step.seqList,Step.exec,Store.put,t,left,right,li,rj,lu',rv',lu,rv]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,xs,p,0,rfl,?_,?_,?_,⟨0,xs.length+1,?_,?_,?_,?_⟩,?_⟩
  · apply header tree _ _ _ lk rk <;> simp +decide [t,Store.put,rt,left,right,li,rj,lu,rv]
  · simp +decide [t,Store.put,rt];exact .live tree
  · simp +decide [t,Store.put,left]
  · simp +decide [t,Store.put,right]
  · simp +decide [t,Store.put]
    exact .climb ⟨path,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  · simp +decide [t,Store.put,ptr_zero]
  · simp +decide [t,Store.put,ptr_past]
  · constructor <;> simp [Splitter.ClosedTree.reindex,CertRefine.SplitterIO.allBoth,values]
  · simp [openPhi,values,closedSinglePhi]

theorem close_runs (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a)
    (heap : s.heap = a ∪ f) (dis : a.Disjoint f) :
    ∃ t q h, fastSplitter.close.Runs s t 42 (s.size+1) ∧ TieBookWrapper.Split t.heap h f ∧
      Sealed (t.reg 0) es q h ∧ q ≤ openPhi es p := by
  let u := s.put 27 .nil
  have cp : Splitter.Full.testInit.Runs s u 1 s.size := Assignment.runs rfl
  have us : u.size = s.size := rfl
  obtain ⟨xs,model,rfl,left,right⟩ := rep.unpack
  rcases model with ⟨nil,rfl,rfl,rfl⟩ | ⟨root,rt,tree⟩
  · have test : (Comparison.equal 0 27).target u = some true := by
      simp +decide [Comparison.target,u,Store.put,nil]
    have n : u.reg 0 = .nil := by simp +decide [u,Store.put,nil]
    exact ⟨u,0,∅,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.skip_runs u))).mono
      (by decide) (by omega),⟨heap,dis⟩,⟨.inl ⟨n,rfl,rfl,rfl⟩,by simp [n],by simp,
        by simp [Targets],by simp [n]⟩,Nat.zero_le _⟩
  have ur : u.reg 0 = .ptr root := by simp +decide [u,Store.put,rt]
  have test : (Comparison.equal 0 27).target u = some false := by
    simp [Comparison.target,u,Store.put,rt]
  obtain ⟨v,go,hv,safe,r⟩ := prepare tree ur
    (by simp +decide [u,Store.put,left,FingerTree24SplitJoin.endWord,firstPtr])
    (by simp +decide [u,Store.put,right,FingerTree24SplitJoin.endWord,lastPtr]) heap
  obtain ⟨t,h,last,out,d,_,hdr⟩ := pack_runs false (hv.trans heap) dis
  have := go.output_size
  exact ⟨t,_,h,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.seq_runs 27 go last))).mono
    le_rfl (by omega),⟨out,d⟩,packed tree r hdr safe,le_rfl⟩

end Payload
end DCH.Unified.Merger.DisjointCoreCreate

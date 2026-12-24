module
public import DCH.Unified.Merger.SplitterFast.Closed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def init : Micro := .seqList [.const 0 6,.read 24 parentField 7,.read 25 parentField 8,
  .clear 9,.clear 10,.clear 11]
def close : Code := Routine.seq 27 Full.testInit <| Routine.branch (.equal 0 27) (.skip 32 10)
  (Routine.seq 27 (init.toRoutine 27) (pack false))

variable {s : Mem} {a f : Rows} {p : ℕ} {es : Entries}

theorem init_runs {root : ℕ} {xs : List Item} (tree : Tree24Model root xs p a)
    (rt : s.reg 0 = .ptr root) (left : s.reg 24 = firstPtr xs) (right : s.reg 25 = lastPtr xs)
    (heap : s.heap = a ∪ f) :
    ∃ t, (init.toRoutine 27).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      Single t.reg (values xs) (SplitterIO.allBoth _) (openPhi (values xs) p) a := by
  obtain ⟨_,seg⟩ := rootSegment tree
  obtain ⟨d,_,_,b⟩ := seg.view
  obtain ⟨x,y,path,l,r⟩ := (Ladder.top b).bottom
  obtain ⟨i,u,li,lk,lu⟩ := l.resolve_left (by simp [Node.w])
  obtain ⟨j,v,rj,rk,rv⟩ := r.resolve_left (by simp [Node.w])
  have lu' : s.heap.lookup i = some u := by rw [heap];exact lookup_union_owned lk
  have rv' : s.heap.lookup j = some v := by rw [heap];exact lookup_union_owned rk
  let t := (((((s.put 6 (.scalar 0)).put 7 x.w).put 8 y.w).put 9 .nil).put 10 .nil).put 11 .nil
  have ev : init.exec s = some t := by
    simp +decide [init,Step.seqList,Step.exec,Store.put,t,left,right,li,rj,lu',rv',lu,rv]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,xs,p,0,rfl,?_,?_,?_,⟨0,xs.length+1,?_,?_,?_,?_⟩,?_⟩
  · simp +decide [t,Store.put,rt];exact .live tree
  · simp +decide [t,Store.put,left]
  · simp +decide [t,Store.put,right]
  · simp +decide [t,Store.put]
    exact .climb ⟨path,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  · simp +decide [t,Store.put,ptr_zero]
  · simp +decide [t,Store.put,ptr_past]
  · constructor <;> simp [reindex,SplitterIO.allBoth,values]
  · simp [openPhi,values,closedSinglePhi]

theorem close_constant (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a)
    (heap : s.heap = a ∪ f) (dis : a.Disjoint f) :
    ∃ t q h, close.Runs s t 42 (s.size+1) ∧ t.heap = h ∪ f ∧ h.Disjoint f ∧
      closed (t.reg 0) es (SplitterIO.allBoth _) q h ∧ q ≤ openPhi es p ∧
      h.keys.card ≤ a.keys.card+1 := by
  let u := s.put 27 .nil
  have cp : Full.testInit.Runs s u 1 s.size := Assignment.runs rfl
  have us : u.size = s.size := rfl
  obtain ⟨xs,model,rfl,left,right⟩ := rep.unpack
  rcases model with ⟨nil,rfl,rfl,rfl⟩ | ⟨root,rt,tree⟩
  · have test : (Comparison.equal 0 27).target u = some true := by
      simp +decide [Comparison.target,u,Store.put,nil]
    exact ⟨u,0,∅,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.skip_runs u))).mono
      (by decide) (by omega),heap,dis,.inl ⟨by simp +decide [u,Store.put,nil],rfl,rfl,rfl⟩,
      Nat.zero_le _,by omega⟩
  have ur : u.reg 0 = .ptr root := by simp +decide [u,Store.put,rt]
  have test : (Comparison.equal 0 27).target u = some false := by
    simp [Comparison.target,u,Store.put,rt]
  obtain ⟨v,go,hv,r⟩ := init_runs tree ur
    (by simp +decide [u,Store.put,left,FingerTree24SplitJoin.endWord,firstPtr])
    (by simp +decide [u,Store.put,right,FingerTree24SplitJoin.endWord,lastPtr]) heap
  obtain ⟨t,h,last,out,d,_,hdr⟩ := pack_runs false (hv.trans heap) dis
  have := go.output_size
  exact ⟨t,_,h,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.seq_runs 27 go last))).mono
    le_rfl (by omega),out,d,.inr ⟨by simp [FingerTree24SplitJoin.entries,tree.nonempty],false,_,_,hdr,r⟩,le_rfl,hdr.card.le⟩

theorem close_runs (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a)
    (heap : s.heap = a ∪ f) (dis : a.Disjoint f) :
    ∃ t q h k, close.Runs s t k (f.keys.card+cap*(1+es.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg 0) es (SplitterIO.allBoth _) q h ∧
      k+q ≤ openPhi es p + cap := by
  obtain ⟨t,q,h,run,out,d,r,le,_⟩ := close_constant rep heap dis
  have := cap_min
  refine ⟨t,q,h,_,run.mono le_rfl ?_,out,d,r,by omega⟩
  rw [Store.size,heap,rows_union_card dis]
  have := room es.length
  obtain ⟨ys,model,rfl,_⟩ := rep.unpack
  simp only [FingerTree24SplitJoin.entries,List.length_map] at *
  have := model.card_le
  omega

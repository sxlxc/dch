module
public import DCH.Unified.Merger.DisjointCoreCreate.Wire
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

namespace Merge

def move (i : R) : Micro := .seqList [.write i 9 2,.copy i 2,.read i 1 i,
  .ifEq 0 8 (.copy 1 3) (.copy 0 3)]

def takeOne (i : R) := lift ((move i).toRoutine 8)
def load : Micro := .seq (.read 0 2 4) (.read 1 2 5)
def decideSide := seq (seq (lift (load.toRoutine 8)) (compareX 4 5 6))
  (branch 6 7 (takeOne 1) (takeOne 0))
def step := branch 0 8 (takeOne 1) (branch 1 8 (takeOne 0) decideSide)
def rate := predClock polyCmpX + 40

structure At (s : Mem) (h : Heap) (xs ys zs : List Loc) : Prop where
  heap : s.heap = wire 9 h zs
  left : s.reg 0 = first xs
  right : s.reg 1 = first ys
  stack : s.reg 2 = first zs
  flag : s.reg 3 = first (xs ++ ys)
  gt : s.reg 7 = value .gt
  nil : s.reg 8 = .nil

variable {h : Heap} {x y : Loc} {xs ys zs : List Loc} {s : Mem}

theorem left_run (a : At s h (x::xs) ys zs) (st : Stream h (x::xs)) (n : x.addr ∉ ids zs) :
    ∃ t, Run (takeOne 0) s t 9 s.size ∧ At t h xs ys (x::zs) := by
  obtain ⟨r,lk,next_⟩ := st.2.1
  have rd : s.heap.lookup x.addr = some r := by rw [a.heap,outside n,lk]
  let t : Mem := ⟨(((s.put 2 (.ptr x.addr)).put 0 (first xs)).put 3 (first (xs++ys))).reg,
    wire 9 h (x::zs)⟩
  have cur : s.reg 0 = .ptr x.addr := a.left
  have ev : (move 0).exec s = some t := by
    cases xs <;>
      simp +decide [move,Step.seqList,Step.exec,Store.put,t,cur,a.stack,a.nil,a.right,rd,
        wire_cons lk n,← a.heap,first,front,optPtr,next_]
  exact ⟨t,(bank (Step.sound _ _ ev).1).mono (by decide) le_rfl,
    rfl,by simp +decide [t,Store.put],by simp +decide [t,Store.put,a.right],
    by simp +decide [t,Store.put];rfl,by simp [t,Store.put],
    by simp +decide [t,Store.put,a.gt],by simp +decide [t,Store.put,a.nil]⟩

theorem right_run (a : At s h xs (y::ys) zs) (st : Stream h (y::ys)) (n : y.addr ∉ ids zs) :
    ∃ t, Run (takeOne 1) s t 9 s.size ∧ At t h xs ys (y::zs) := by
  obtain ⟨r,lk,next_⟩ := st.2.1
  have rd : s.heap.lookup y.addr = some r := by rw [a.heap,outside n,lk]
  let t : Mem := ⟨(((s.put 2 (.ptr y.addr)).put 1 (first ys)).put 3 (first (xs++ys))).reg,
    wire 9 h (y::zs)⟩
  have cur : s.reg 1 = .ptr y.addr := a.right
  have ev : (move 1).exec s = some t := by
    cases xs <;>
      simp +decide [move,Step.seqList,Step.exec,Store.put,t,cur,a.stack,a.nil,a.left,rd,
        wire_cons lk n,← a.heap,first,front,optPtr,next_]
  exact ⟨t,(bank (Step.sound _ _ ev).1).mono (by decide) le_rfl,
    rfl,by simp +decide [t,Store.put,a.left],by simp +decide [t,Store.put],
    by simp +decide [t,Store.put];rfl,by simp [t,Store.put],
    by simp +decide [t,Store.put,a.gt],by simp +decide [t,Store.put,a.nil]⟩

theorem probe (a : At s h (x::xs) (y::ys) zs) (p : Ready h x) (q : Ready h y)
    (ok : ∀ v ∈ zs, Ready h v) (nx : x.addr ∉ ids zs) (ny : y.addr ∉ ids zs) :
    ∃ t, Run (seq (lift (load.toRoutine 8)) (compareX 4 5 6)) s t
      (3+1+(predClock polyCmpX+15)) s.size ∧ At t h (x::xs) (y::ys) zs ∧
      t.reg 6 = value (cmp x.point y.point) := by
  obtain ⟨r,lr,hx,_⟩ := p.row
  obtain ⟨u,lu,hy,_⟩ := q.row
  let v := (s.put 4 (.ptr x.cache)).put 5 (.ptr y.cache)
  have ev : load.exec s = some v := by
    have lx : s.reg 0 = .ptr x.addr := a.left
    have ly : s.reg 1 = .ptr y.addr := a.right
    simp +decide [load,Step.exec,v,Store.put,lx,ly,a.heap,outside nx,outside ny,lr,lu,hx,hy]
  have one : Run (lift (load.toRoutine 8)) s v 3 s.size := bank (Step.sound _ _ ev).1
  have px : point v.heap (v.reg 4) x.point :=
    p.test (by simp +decide [v,Store.put]) (by change s.heap.lookup _ = _;rw [a.heap,outside (p.cache_out ok)])
  have py : point v.heap (v.reg 5) y.point :=
    q.test (by simp [v,Store.put]) (by change s.heap.lookup _ = _;rw [a.heap,outside (q.cache_out ok)])
  refine ⟨_,(one.then (compareX_runs 6 px py)).mono le_rfl (max_le le_rfl le_rfl),
    ⟨a.heap,?_,?_,?_,?_,?_,?_⟩,by simp [Store.put]⟩
  all_goals simp +decide [v,Store.put,a.left,a.right,a.stack,a.flag,a.gt,a.nil]

end Merge

end DCH.Unified.Merger.DisjointCoreCreate

module
public import DCH.Unified.Merger.DisjointCoreCreate.FindPlan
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

open Bridge SymbolicCreate
namespace Find

variable {x : Data} {d : Bool} {h : Heap} {v : Loc}

structure Read (h : Heap) (v : Loc) : Prop where
  cache : point h (.ptr v.cache) v.point
  loc : ∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache ∧ r 5 = .ptr v.node

theorem read (ls : ∀ b, Lane x h b) (mem : v ∈ x.all) : Read h v := by
  have get {b} (m : v ∈ x.lane b) : Read h v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,_,c,_,_,_,lk⟩ := (ls b).cells _ hi
    exact ⟨⟨_,rfl,_,c,rfl,rfl,rfl⟩,_,lk,rfl,rfl⟩
  exact (List.mem_append.mp mem).elim (get (b:=false)) (get (b:=true))

theorem endRead (lane_ : Lane x h d) (end_ : Terminal (x.lane d) v) :
    ∃ r, h.lookup v.addr = some r ∧ r 1 = .nil := by
  obtain ⟨a,e⟩ := end_
  have path := Cuts.path_from (xs:=a) (vs:=[v]) lane_ e
  obtain ⟨_,lk,n,_⟩ := path.1
  exact ⟨_,lk,n⟩

theorem nextRead (lane_ : Lane x h d) (m : v ∈ x.lane d) :
    ∃ r, h.lookup v.addr = some r := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,_,_,_,lk⟩ := lane_.cells _ hi
  exact ⟨_,lk⟩

structure At (s : Mem) (u b : Loc) : Prop where
  first : s.reg 6 = .ptr u.addr
  second : s.reg 7 = .ptr b.addr
  nil : s.reg 8 = .nil
  more : s.reg 9 ≠ .nil
  pos : s.reg 14 = value .gt
  neg : s.reg 15 = value .lt

def forwardRead : Micro := .seqList [.read 6 2 0,.read 7 2 1,.read 6 1 2]
def forwardStep : Micro := .ifEq 10 14 (.ifEq 2 8 (.clear 9) (.copy 2 6)) (.clear 9)
def push := seq (lift (forwardRead.toRoutine 8)) (seq (compareX 1 0 10)
  (lift (forwardStep.toRoutine 8)))
def pushRate := predClock polyCmpX+32

variable {s : Mem} {u q : Loc}

theorem forward_run (a : At s u q) (l : Read s.heap u) (r : Read s.heap q)
    {w : Row} (lk : s.heap.lookup u.addr = some w) :
    ∃ t, Run push s t pushRate s.size ∧ t.heap = s.heap ∧
      t.reg 6 = (if cmp q.point u.point = .gt ∧ w 1 ≠ .nil then w 1 else .ptr u.addr) ∧
      t.reg 9 = (if cmp q.point u.point = .gt ∧ w 1 ≠ .nil then s.reg 9 else .nil) ∧
      t.reg 7 = s.reg 7 ∧ t.reg 8 = s.reg 8 ∧ t.reg 14 = s.reg 14 ∧ t.reg 15 = s.reg 15 := by
  obtain ⟨row,h,c,_⟩ := l.loc
  rw [lk,Option.some.injEq] at h;subst row
  obtain ⟨_,h',d,_⟩ := r.loc
  let y := ((s.put 0 (.ptr u.cache)).put 1 (.ptr q.cache)).put 2 (w 1)
  let z := y.put 10 (value (cmp q.point u.point))
  have one : (forwardRead.toRoutine 8).Runs s y 5 s.size := (Step.sound _ _
    (by simp +decide [forwardRead,Step.seqList,Step.exec,y,Store.put,a.first,a.second,lk,h',c,d])).1
  have two := compareX_runs (s:=y) (a:=1) (b:=0) 10 r.cache l.cache
  have cost : forwardStep.cost ≤ 10 := by decide
  by_cases e : cmp q.point u.point = .gt ∧ w 1 ≠ .nil
  · have ev : forwardStep.exec z = some (z.put 6 (w 1)) := by
      simp +decide [forwardStep,Step.exec,z,y,Store.put,a.pos,a.nil,e.1,e.2]
    refine ⟨_,((bank one).then (two.then (bank (Step.sound _ _ ev).1))).mono
      (by
      unfold pushRate;omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,?_⟩
    simp +decide [z,y,Store.put,e.1,e.2]
  have ev : forwardStep.exec z = some (z.put 9 .nil) := by
    simp +decide [forwardStep,Step.exec,z,y,Store.put,a.pos,a.nil,value_inj]
    grind
  refine ⟨_,((bank one).then (two.then (bank (Step.sound _ _ ev).1))).mono
    (by
      unfold pushRate;omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,?_⟩
  simp +decide [z,y,Store.put,e,a.first]

end Find
end DCH.Unified.Merger.DisjointCoreCreate

module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Run
import Mathlib.Tactic

/-! Read the current site and dispatch by endpoint kind. Crossings are left untouched. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed.Meter
open TieBookWrapper (Row)
open SymbolicApply (TaggedPointRow)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr ifEq ifEq_true ifEq_false)
variable {s t u : Splitter.Mem} {line : Line} {a b : Loc} {data : Data} {sd : Bool}
  {x y : Bool} {k : Cut} {vs : List Loc}

variable {z : SiteData} {east : Bool} {lo hi : Loc} {pre post : List Loc}

def readKind (east : Bool) : Splitter.Micro :=
  .seqList [.read 16 (boundField east) 20,.read 20 0 21,.const 0 22]

def beginRay : Splitter.Micro :=
  .seqList [.read 20 2 20,.read 20 0 21,.read 20 1 22,.copy 17 23]

def ray (east : Bool) := Routine.seq 31 (beginRay.toRoutine 31) (loop east)
def check (east : Bool) := Routine.seq 31 ((readKind east).toRoutine 31)
  (ifEq 21 22 (.skip _ _) (ray east))

def time (east : Bool) (n : ℕ) := 6 + (8 + ((bodyFee east + 2) * (n+1) + 1) + 1)

structure Site (h : Heap) (z : SiteData) (east : Bool) : Prop where
  header : ∃ row, h.lookup z.addr = some row ∧ row (boundField east) = .ptr (boundary z east).addr
  desc : ∃ stop, h.lookup (boundary z east).addr = some (boundRow (boundary z east) stop)
  lines : ∀ l ∈ (boundary z east).line, h.lookup l.addr = some (lineRow l)

theorem readKind_runs (site : Site s.heap z east) (head : s.reg 16 = .ptr z.addr) :
    ∃ t, ((readKind east).toRoutine 31).Runs s t 5 s.size ∧ Keep s t ∧ t.heap = s.heap ∧
      t.reg 20 = .ptr (boundary z east).addr ∧
      (t.reg 21 = t.reg 22 ↔ (boundary z east).kind = .equality) := by
  obtain ⟨_,lookup,ptr⟩ := site.header
  obtain ⟨_,rd⟩ := site.desc
  let t := ((s.put 20 (.ptr (boundary z east).addr)).put 21
    (.scalar (boundary z east).kind.code)).put 22 (.scalar 0)
  have ev : (readKind east).exec s = some t := by
    simp +decide [readKind,Step.seqList,Step.exec,t,Store.put,head,lookup,ptr,rd,boundRow]
  refine ⟨_,(Step.sound _ _ ev).1,?_,rfl,rfl,?_⟩
  · intro i lo hi;simp (disch:=omega) [t,Store.put,Function.update_of_ne]
  change Word.scalar (boundary z east).kind.code = .scalar 0 ↔ _
  cases (boundary z east).kind <;> norm_num [Kind.code]

theorem beginRay_runs (site : Site s.heap z east) (ptr : s.reg 20 = .ptr (boundary z east).addr)
    (stored : (boundary z east).line = some line)
    (west : s.reg 17 = .ptr lo.cache) (stop : s.reg 18 = .ptr hi.cache) (zero : s.reg 19 = .nil)
    (left : TaggedPointRow s.heap line.a.cache line.a.point)
    (right : TaggedPointRow s.heap line.b.cache line.b.point) :
    ∃ t, (beginRay.toRoutine 31).Runs s t 7 s.size ∧ Keep s t ∧ t.heap = s.heap ∧
      Position t line lo hi := by
  obtain ⟨_,rd⟩ := site.desc
  have read := site.lines line stored
  let t := (((s.put 20 (.ptr line.addr)).put 21 (.ptr line.a.cache)).put 22
    (.ptr line.b.cache)).put 23 (.ptr lo.cache)
  have ev : beginRay.exec s = some t := by
    simp +decide [beginRay,Step.seqList,Step.exec,t,Store.put,ptr,rd,west,boundRow,
      stored,optPtr,read,lineRow]
  exact ⟨_,(Step.sound _ _ ev).1,by
    intro i lo hi;simp (disch:=omega) [t,Store.put,Function.update_of_ne],rfl,
    stop,zero,rfl,rfl,rfl,rfl,read,left,right⟩

theorem check_runs (site : Site s.heap z east) (head : s.reg 16 = .ptr z.addr)
    (west : s.reg 17 = .ptr lo.cache) (stop : s.reg 18 = .ptr hi.cache) (zero : s.reg 19 = .nil)
    (line : (boundary z east).kind ≠ .equality → ∃ l, (boundary z east).kind = .established ∧
      (boundary z east).line = some l ∧ TaggedPointRow s.heap l.a.cache l.a.point ∧
      TaggedPointRow s.heap l.b.cache l.b.point)
    (pin : PinnedLane data s.heap sd) (cut : data.lane sd = pre ++ lo :: (vs ++ hi :: post))
    (unique : ((data.lane sd).map Loc.addr).Nodup)
    (plain : ∀ v ∈ lo::(vs++[hi]), ¬scalarTag s.heap v.addr)
    (links : ∀ v ∈ lo::(vs++[hi]), ∃ row, s.heap.lookup v.cache = some row ∧ row 6 = .ptr v.addr) :
    ∃ t, (check east).Runs s t (time east vs.length) s.size ∧ Keep s t ∧
      (((boundary z east).kind = .equality ∧ t.heap = s.heap) ∨
      ((boundary z east).kind = .established ∧ ∃ l, (boundary z east).line = some l ∧
        Outcome data sd l east (lo::(vs++[hi])) s.heap t.heap)) := by
  obtain ⟨u,go,k,hp,ptr,eq⟩ := readKind_runs site head
  by_cases hit : (boundary z east).kind = .equality
  · have call := ifEq_true (Q:=ray east) (eq.mpr hit) (Routine.skip_runs u)
    exact ⟨u,(Routine.seq_runs 31 go call).mono (by unfold time;omega)
      (by simp [Store.size,hp]),k,Or.inl ⟨hit,hp⟩⟩
  obtain ⟨l,kind,m,left,right⟩ := line hit
  obtain ⟨v,start,keep,heap,pos⟩ := beginRay_runs (z:=z) (east:=east)
    (by rw [hp];exact site) ptr m ((k _ (by decide) (by decide)).trans west)
    ((k _ (by decide) (by decide)).trans stop) ((k _ (by decide) (by decide)).trans zero)
    (by rw [hp];exact left) (by rw [hp];exact right)
  obtain ⟨t,run,kv,res⟩ := loop_runs (pre:=pre) (vs:=vs++[hi]) (post:=post) east pos
    (show PinnedLane data v.heap sd by rw [heap,hp];exact pin)
    (by simpa using cut) (by rw [← List.cons_append,List.getLast?_append_of_ne_nil _ (by simp)];rfl) unique
    (by rw [heap,hp];exact plain) (by rw [heap,hp];exact links)
  rw [heap,hp] at res
  have call := ifEq_false (P:=.skip _ _) (mt eq.mp hit) (Routine.seq_runs 31 start run)
  exact ⟨t,(Routine.seq_runs 31 go call).mono (by simp [time])
    (by simp [Store.size,heap,hp]),(k.trans keep).trans kv,Or.inr ⟨kind,l,m,res⟩⟩
end Fixed.Meter
end DCH.Unified.Merger.PhysMergerFinal.Start

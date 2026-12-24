module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Filter
import Mathlib.Tactic

/-! One step takes the successor, checks the new segment and writes a new ray descriptor exactly on success. -/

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

open DCH.Unified.JoinDelete (rCopy rCopy_runs)
open DisjointCoreTwoPhase.Scan (record)
variable {hi : Loc} {pre post : List Loc}

def Keep (s t : Splitter.Mem) :=
  ∀ i : Fin 32, 16 ≤ i.val → i.val ≤ 19 → t.reg i = s.reg i

theorem Keep.trans (h : Keep s t) (g : Keep t u) : Keep s u :=
  fun i lo hi => (g i lo hi).trans (h i lo hi)

theorem Kept.keep (h : Kept s t) : Keep s t := fun i lo _ => h.2 i lo

structure Position (s : Splitter.Mem) (line : Line) (a hi : Loc) : Prop where
  stop : s.reg 18 = .ptr hi.cache
  zero : s.reg 19 = .nil
  desc : s.reg 20 = .ptr line.addr
  rayL : s.reg 21 = .ptr line.a.cache
  rayR : s.reg 22 = .ptr line.b.cache
  cur : s.reg 23 = .ptr a.cache
  row : s.heap.lookup line.addr = some (lineRow line)
  left : TaggedPointRow s.heap line.a.cache line.a.point
  right : TaggedPointRow s.heap line.b.cache line.b.point

theorem Position.keep (h : Position s line a hi) (k : Kept s t) : Position t line a hi := by
  refine ⟨(k.2 _ (by decide)).trans h.stop,(k.2 _ (by decide)).trans h.zero,
    (k.2 _ (by decide)).trans h.desc,(k.2 _ (by decide)).trans h.rayL,
    (k.2 _ (by decide)).trans h.rayR,(k.2 _ (by decide)).trans h.cur,?_,?_,?_⟩
  all_goals rw [k.1];first | exact h.row | exact h.left | exact h.right

def pull : Splitter.Micro := .seqList [
  .read 23 6 24,.read 24 1 25,.read 25 2 26,.read 24 7 27,.read 25 7 28]

theorem pull_runs (pos : Position s line a hi) (pin : PinnedLane data s.heap sd)
    (cut : data.lane sd = pre ++ a :: b :: post)
    (pa : ¬scalarTag s.heap a.addr) (pb : ¬scalarTag s.heap b.addr)
    (link : ∃ row, s.heap.lookup a.cache = some row ∧ row 6 = .ptr a.addr) :
    ∃ t, (pull.toRoutine 31).Runs s t 9 s.size ∧ t.heap = s.heap ∧ Keep s t ∧
      Position t line a hi ∧ Args t line a b := by
  obtain ⟨_,ca,ptr⟩ := link
  obtain ⟨_,lk,next,_,_,xa⟩ := pin.links _ _ _ cut
  change _ = Word.ptr b.addr at next
  obtain ⟨_,rd,_,cache,_,xb⟩ := pin.links (pre ++ [a]) b post (by simpa using cut)
  have xa := xa.resolve_right (fun hit => pa ⟨_,lk,hit.1⟩)
  have xb := xb.resolve_right (fun hit => pb ⟨_,rd,hit.1⟩)
  let t := (((((s.put 24 (.ptr a.addr)).put 25 (.ptr b.addr)).put 26 (.ptr b.cache)).put
    27 (optPtr a.shortcut)).put 28 (optPtr b.shortcut))
  have ev : pull.exec s = some t := by
    simp +decide [pull,Step.seqList,Step.exec,t,Store.put,pos.cur,ca,ptr,lk,next,rd,cache,xa,xb]
  exact ⟨_,(Step.sound _ _ ev).1,rfl,by
      intro i lo hi;simp (disch:=omega) [t,Store.put,Function.update_of_ne],
    ⟨pos.stop,pos.zero,pos.desc,pos.rayL,pos.rayR,pos.cur,pos.row,pos.left,pos.right⟩,
    pos.zero,pos.rayL,pos.rayR,pos.cur,rfl,rfl,rfl,pos.left,pos.right,
    pin.caches _ (by simp [cut]),pin.caches _ (by simp [cut])⟩

def write : Splitter.Micro := .seqList [
  .write 20 2 23,.write 20 3 26,.write 20 4 19,.copy 18 23]

theorem write_runs (pos : Position s line a hi) (h : Args s line a b) :
    ∃ t, (write.toRoutine 31).Runs s t 7 s.size ∧ Keep s t ∧
      t.heap = s.heap.insert line.addr (lineRow (DisjointCoreTwoPhase.Scan.record line a (some b) none)) ∧
      t.reg 23 = t.reg 18 := by
  let t : Splitter.Mem := ⟨(s.put 23 (s.reg 18)).reg,
    s.heap.insert line.addr (lineRow (DisjointCoreTwoPhase.Scan.record line a (some b) none))⟩
  have ev : write.exec s = some t := by
    simp +decide [write,Step.seqList,Step.exec,t,Store.put,pos.desc,pos.row,h.west,h.east,h.zero]
    congr 1
    funext i;fin_cases i <;> rfl
  exact ⟨_,(Step.sound _ _ ev).1,by intro i lo hi;simp (disch:=omega)
    [t,Store.put,Function.update_of_ne],rfl,rfl⟩

def body (east : Bool) := Routine.seq 31 (pull.toRoutine 31)
  (.seq 31 (measure east) (ifEq 14 19 (rCopy 26 23) (write.toRoutine 31)))

def bodyFee (east : Bool) := 10 + (measureFee east + 1 + 8)

theorem body_runs (east : Bool) (pos : Position s line a hi) (pin : PinnedLane data s.heap sd)
    (cut : data.lane sd = pre ++ a :: b :: post)
    (pa : ¬scalarTag s.heap a.addr) (pb : ¬scalarTag s.heap b.addr)
    (link : ∃ row, s.heap.lookup a.cache = some row ∧ row 6 = .ptr a.addr) :
    ∃ t, (body east).Runs s t (bodyFee east) s.size ∧ Keep s t ∧
      ((Safe data sd line east a b = true ∧
         t.heap = s.heap.insert line.addr (lineRow (DisjointCoreTwoPhase.Scan.record line a (some b) none)) ∧
         t.reg 23 = t.reg 18) ∨
       (Safe data sd line east a b ≠ true ∧ t.heap = s.heap ∧ Position t line b hi)) := by
  obtain ⟨u,go,hp,keep,next,args⟩ := pull_runs pos pin cut pa pb link
  have p : PinnedLane data u.heap sd := hp.symm ▸ pin
  obtain ⟨v,check,kv,bit⟩ := measure_runs east args p (by simp [cut]) (by simp [cut])
  have nav := next.keep kv
  have av := args.keep kv
  have k := keep.trans kv.keep
  by_cases ok : Safe data sd line east a b = true
  · obtain ⟨t,commit,kt,stored,stop⟩ := write_runs nav av
    have ne : v.reg 14 ≠ v.reg 19 := by simp [bit,ok,Shadow.bit,nav.zero]
    have call := ifEq_false (P:=rCopy 26 23) ne commit
    exact ⟨t,(Routine.seq_runs 31 go (Routine.seq_runs 31 check call)).mono le_rfl
      (by simp [Store.size,kv.1,hp]),k.trans kt,Or.inl ⟨ok,by rw [stored,kv.1,hp],stop⟩⟩
  have eq : v.reg 14 = v.reg 19 := by simp [bit,ok,Shadow.bit,nav.zero]
  have call := ifEq_true (Q:=write.toRoutine 31) eq ((rCopy_runs v 26 23).mono (by decide : 1 ≤ 7) le_rfl)
  exact ⟨_,(Routine.seq_runs 31 go (Routine.seq_runs 31 check call)).mono le_rfl
    (by simp [Store.size,kv.1,hp]),k.trans (by
      intro i lo hi;simp (disch:=omega) [Store.put,Function.update_of_ne]),
    Or.inr ⟨ok,kv.1.trans hp,nav.stop,nav.zero,nav.desc,nav.rayL,nav.rayR,
      av.east,nav.row,nav.left,nav.right⟩⟩
end Fixed.Meter
end DCH.Unified.Merger.PhysMergerFinal.Start

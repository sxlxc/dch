module
public import DCH.Unified.Merger.DisjointCoreCreate.SelectionJudge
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

open MergerBands MergerInit SymbolicCreate
open MergerInit.Selection (Ready Bounds Candidates Owned commit ignoreRow judge judge_runs
  Judged peek finish_runs skip_runs pending entryRow bandRow col_mono append_entry grow)
open MergerBands.Gaps
namespace Origins

/-- Save the accepted origin in field zero. Keep the right and left exit
columns in fields one and three. Field nine links the temporary allocations. -/
def record : Micro := .seqList [.read 0 3 5,.read 0 0 6,.read 0 1 7,.read 0 2 0,
  .alloc 15,.write 15 0 5,.write 15 1 7,.write 15 2 11,.write 15 3 6,.write 15 9 12,
  .copy 15 11,.copy 15 12,.copy 7 2]

def hit (m : Marker) : Exit := (m.origin,m.right)
def groups : List SymGap → List Marker → List Band
  | [],_ => []
  | g::gs,ms =>
    let p := takeBand g ms
    ⟨g.lo,g.hi,(keepBand g p.taken).map hit⟩ :: groups gs p.rest

variable {B : Retain.Book} {s : Mem} {f : Heap} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap} {m : Marker}

structure Retained (h : Heap) (head : Word) (m : Marker) : Prop where
  entry : ∃ i r, head = .ptr i ∧ h.lookup i = some r ∧
    column h (r 0) m.origin ∧ column h (r 3) m.left ∧ column h (r 1) m.right

theorem record_runs (a : Retain.Ready B f s gs (m::ms) p bs xs) (take : accept p m = true) :
    ∃ t, Run (lift (record.toRoutine 8)) s t 25 (s.size+1) ∧
      Retain.Ready B f t gs ms (some m.right) bs (xs ++ [hit m]) ∧ Retained t.heap (t.reg 11) m := by
  obtain ⟨i,r,head,rd,lo,left,hi,saved,tail⟩ := Retain.peek a.stream
  let j := s.heap.keys.sup Nat.succ
  let v := entryRow (r 3) (r 1) (s.reg 11) (r 0) (s.reg 12)
  let u := (((((((s.put 5 (r 3)).put 6 (r 0)).put 7 (r 1)).put 0 (r 2)).put 15 (.ptr j)).put 11
    (.ptr j)).put 12 (.ptr j)).put 2 (r 1)
  let t : Mem := ⟨u.reg,s.heap.insert j v⟩
  have lk := a.mem.inc _ _ rd
  have exec : record.exec s = some t := by
    simp +decide [record,Step.seqList,Step.exec,head,lk,t,u,j,v,entryRow,bandRow,CertRefine.directoryRow,Store.put]
  have fresh : j ∉ s.heap := fresh_notMem_heap _
  have more : HeapSub s.heap t.heap := grow fresh
  have inc : HeapSub f t.heap := fun _ _ l => more _ _ (a.mem.inc _ _ l)
  have stored : t.heap.lookup j = some v := Finmap.lookup_insert _
  have kept : Retained t.heap (t.reg 11) m :=
    ⟨j,v,by simp +decide [t,u,Store.put],stored,col_mono lo inc,col_mono left inc,col_mono hi inc⟩
  refine ⟨t,bank (Step.sound _ _ exec).1,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,a.gates⟩,kept⟩
  · rw [show t.reg 12 = .ptr j by simp +decide [t,u,Store.put],
      show t.reg 10 = s.reg 10 by simp +decide [t,u,Store.put]]
    exact a.mem.entry fresh (by simp [v,entryRow])
  · rw [show t.reg 10 = s.reg 10 by simp +decide [t,u,Store.put]];exact a.rows.mono more
  · rw [show t.reg 11 = .ptr j by simp +decide [t,u,Store.put]]
    have mem : m ∈ B.ms := a.sub (by simp [greedy,take])
    have c : Retain.Col B t.heap (r 3) m.origin :=
      ⟨col_mono lo inc,fun _ _ => ⟨m,mem,rfl,saved.mono inc⟩⟩
    exact Retain.append_entry (x:=m.origin) (y:=m.right) (a.entries.mono more) stored
      (by simpa [v,entryRow,bandRow,CertRefine.directoryRow] using c)
      (by simp [v,entryRow,bandRow,CertRefine.directoryRow])
  · simp +decide [t,u,Store.put,a.nil]
  · simp +decide [t,u,Store.put,a.lt]
  · simpa +decide [t,u,Store.put] using a.bounds
  · simpa +decide [t,u,Store.put] using tail
  · simpa +decide [t,u,Store.put,Selection.Previous] using hi
  intro z hz
  exact a.sub (by simp [greedy,take,hz])

end Origins
end DCH.Unified.Merger.DisjointCoreCreate

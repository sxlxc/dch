module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingLost
import Mathlib.Tactic

/-! Skip stationary equality records whose outer edge survives a deletion.
The old key is used only for a pointer comparison. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open FingerTree24Mut (Step)
open scoped Classical

namespace FindCrossing
open Candidate (openCode closedCode)

def advance : Micro := .read 0 9 0

def reference : Micro :=
  .seqList [.read 0 2 3,.read 3 2 3,.read 3 0 4,.read 3 1 5,
    .ifEq 4 1 .skip (.ifEq 5 1 .skip advance)]

def examine (b : Bool) : Micro := .seqList [.read 0 6 3,.read 0 2 4,.read 4 0 4,.const 0 5,
  .const (openCode (!b)) 6,.const (closedCode (!b)) 7,
  .ifEq 4 5 (.ifEq 3 6 reference (.ifEq 3 7 reference advance)) advance]

def search (b : Bool) : ℕ → Micro
  | 0 => .skip
  | n+1 => .seq (examine b) (search b n)

def Edges (h : Heap) (b : Bool) (zs : List SiteData) :=
  ∀ z ∈ zs, Matches b z → ∃ line ∈ z.lo.line, h.lookup line.addr = some (lineRow line)

def Wanted (b : Bool) (i : ℕ) (z : SiteData) := Matches b z ∧ Incident z i

variable {b : Bool} {z : SiteData} {zs : List SiteData} {s : Mem} {i : ℕ}

private theorem reference_exec (work : Worklist s.heap (z::zs)) (ptr : s.reg 0 = .ptr z.addr)
    (key : s.reg 1 = .ptr i) {line : Line} (line_ : line ∈ z.lo.line)
    (edge : s.heap.lookup line.addr = some (lineRow line)) :
    ∃ t, reference.exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = if Incident z i then .ptr z.addr else front (zs.map SiteData.addr) := by
  obtain ⟨p,q,l,r,u,_,rd,lk,_⟩ := work.1
  have eq : z.lo.line = some line := line_
  let t := ((s.put 3 (.ptr line.addr)).put 4 (.ptr line.a.cache)).put 5 (.ptr line.b.cache)
  by_cases hit : line.a.cache = i
  · refine ⟨t,?_,rfl,rfl,rfl,by rw [ite_eq_left ⟨line,line_,.inl hit⟩];exact ptr⟩
    simp +decide [reference,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,
      eq,JoinDelete.optPtr,edge,lineRow,key,t,hit]
  by_cases got : line.b.cache = i
  · refine ⟨t,?_,rfl,rfl,rfl,by rw [ite_eq_left ⟨line,line_,.inr got⟩];exact ptr⟩
    simp +decide [reference,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,
      eq,JoinDelete.optPtr,edge,lineRow,key,t,hit,got]
  refine ⟨t.put 0 (front (zs.map SiteData.addr)),?_,rfl,rfl,rfl,?_⟩
  · simp +decide [reference,advance,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,
      eq,JoinDelete.optPtr,edge,lineRow,key,t,hit,got]
  simp [Incident,eq,hit,got,Store.put]

private theorem examine_exec (work : Worklist s.heap (z::zs)) (ptr : s.reg 0 = .ptr z.addr)
    (key : s.reg 1 = .ptr i) (edges : Edges s.heap b (z::zs)) :
    ∃ t, (examine b).exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = if Wanted b i z then .ptr z.addr else front (zs.map SiteData.addr) := by
  obtain ⟨p,q,l,r,u,_,rd,lk,_⟩ := work.1
  let t := (((((s.put 3 z.flags).put 4 (.scalar z.lo.kind.code)).put 5 (.scalar 0)).put
    6 (.scalar (openCode (!b)))).put 7 (.scalar (closedCode (!b))))
  have kind (k : Kind) : k.code = 0 ↔ k = .equality := by cases k <;> norm_num [Kind.code]
  by_cases hit : Matches b z
  · obtain ⟨line,mem,edge⟩ := edges z List.mem_cons_self hit
    obtain ⟨q,call,hp,k,c,head⟩ := reference_exec (s:=t) work ptr key mem edge
    have eq : (examine b).exec s = reference.exec t := by
      obtain ⟨kind_,one|two⟩ := hit
      · simp +decide [examine,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind_,
          Kind.code,one]
      simp +decide [examine,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind_,
        Kind.code,two]
    exact ⟨q,eq.trans call,hp,k,c,by simpa only [Wanted,hit,true_and] using head⟩
  refine ⟨t.put 0 (front (zs.map SiteData.addr)),?_,rfl,rfl,rfl,
    by rw [ite_eq_right (show ¬Wanted b i z from fun e => hit e.1)];rfl⟩
  by_cases on_ : z.lo.kind = .equality
  · have one : z.flags ≠ .scalar (openCode (!b)) := fun eq => hit ⟨on_,.inl eq⟩
    have two : z.flags ≠ .scalar (closedCode (!b)) := fun eq => hit ⟨on_,.inr eq⟩
    simp +decide [examine,advance,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,
      on_,Kind.code,one,two]
  simp +decide [examine,advance,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind,on_]

private theorem search_exec (n : ℕ)
    (work : Worklist s.heap zs) (head : s.reg 0 = front (zs.map SiteData.addr))
    (key : s.reg 1 = .ptr i) (edges : Edges s.heap b zs)
    (found : ∃ z ∈ zs, Wanted b i z)
    (bound : zs.length ≤ n ∨ ∃ z rest, zs = z::rest ∧ Wanted b i z) :
    ∃ t z, (search b n).exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = .ptr z.addr ∧ z ∈ zs ∧ Wanted b i z := by
  induction n generalizing s zs with
  | zero =>
    rcases bound with short|⟨z,rest,rfl,ok⟩
    · rw [List.length_eq_zero_iff.mp (by omega : zs.length = 0)] at found
      simp at found
    exact ⟨s,z,rfl,rfl,rfl,rfl,head,List.mem_cons_self,ok⟩
  | succ n ih =>
    cases zs with
    | nil => simp at found
    | cons z zs =>
      obtain ⟨u,go,hp,k,c,ptr⟩ := examine_exec work head key edges
      rw [←hp] at work edges
      by_cases yes : Wanted b i z
      · rw [ite_eq_left yes] at ptr
        obtain ⟨t,y,run,eq,before,copy,done,rest⟩ :=
          ih (s:=u) work ptr (k.trans key) edges found (.inr ⟨_,_,rfl,yes⟩)
        exact ⟨t,y,Step.exec_seq go run,eq.trans hp,before.trans k,copy.trans c,done,rest⟩
      rw [ite_eq_right yes] at ptr
      have short : zs.length ≤ n := by
        rcases bound with len|⟨w,rest,same,ok⟩
        · exact Nat.le_of_succ_le_succ len
        cases same
        contradiction
      obtain ⟨y,my,ok⟩ := found
      obtain ⟨t,v,run,eq,before,copy,done,mem,want⟩ := ih (s:=u) work.2 ptr (k.trans key)
        (fun q m => edges q (.tail _ m))
        ⟨y,(List.mem_cons.mp my).resolve_left (fun e => yes (e ▸ ok)),ok⟩ (.inl short)
      exact ⟨t,v,Step.exec_seq go run,eq.trans hp,before.trans k,copy.trans c,done,.tail _ mem,want⟩

def searchRoutine (b : Bool) := (search b 24).toRoutine 0

theorem search_runs (work : Worklist s.heap zs) (head : s.reg 0 = front (zs.map SiteData.addr))
    (key : s.reg 1 = .ptr i) (edges : Edges s.heap b zs)
    (found : ∃ z ∈ zs, Wanted b i z) (small : zs.length ≤ 24) :
    ∃ t z, (searchRoutine b).Runs s t 648 s.size ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = .ptr z.addr ∧ z ∈ zs ∧ Wanted b i z := by
  obtain ⟨t,z,go,result⟩ := search_exec 24 work head key edges found (.inl small)
  have cost : (search b 24).cost = 648 ∧ (search b 24).allocs = 0 := by cases b <;> decide
  have run := (Step.sound _ 0 go).1
  rw [cost.1,cost.2,Nat.add_zero] at run
  exact ⟨t,z,run,result⟩

end FindCrossing

def seekIncident (side : Bool) := RegisterMap.program (FindCrossing.searchRoutine side) FindCrossing.slots

end DCH.Unified.Merger.PhysMergerFinal.Start

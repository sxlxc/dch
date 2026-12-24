module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingBank
public import DCH.Unified.Merger.PhysMergerFinal.LostCrossing
import Mathlib.Tactic

/-! Walk up to 24 headers in their original mixed order. The search
stops advancing as soon as the low endpoint of a stationary site is an
equality. Only the temporary comparison registers and the cursor change. -/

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
open Candidate (closedCode openCode)

abbrev Mem := Store 8 10
abbrev Micro := Step 8 10

def tick (b : Bool) : Micro :=
  let next := Step.read (R:=8) (F:=10) 0 9 0
  .seqList [.read 0 6 3,.read 0 2 4,.read 4 0 4,.const 0 5,
    .const (openCode (!b)) 6,.const (closedCode (!b)) 7,
    .ifEq 4 5 (.ifEq 3 6 .skip (.ifEq 3 7 .skip next)) next]

def walk (b : Bool) : ℕ → Micro
  | 0 => .skip
  | n+1 => .seq (tick b) (walk b n)

def Matches (b : Bool) (z : SiteData) :=
  z.lo.kind = .equality ∧
    (z.flags = .scalar (openCode (!b)) ∨ z.flags = .scalar (closedCode (!b)))

def First (b : Bool) (zs : List SiteData) (z : SiteData) :=
  ∃ pre post, zs = pre ++ z :: post ∧ Matches b z ∧ ∀ y ∈ pre, ¬ Matches b y

variable {b : Bool} {z : SiteData} {zs : List SiteData} {s : Mem}

private theorem kind_eq (k : Kind) : k.code = 0 ↔ k = .equality := by
  cases k <;> norm_num [Kind.code]

private theorem tick_exec (b : Bool) (work : Worklist s.heap (z::zs)) (ptr : s.reg 0 = .ptr z.addr) :
    ∃ t, (tick b).exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = if Matches b z then .ptr z.addr else front (zs.map SiteData.addr) := by
  obtain ⟨p,q,l,r,u,_,rd,lk,_⟩ := work.1
  let t := (((((s.put 3 z.flags).put 4 (.scalar z.lo.kind.code)).put 5 (.scalar 0)).put
    6 (.scalar (openCode (!b)))).put 7 (.scalar (closedCode (!b))))
  by_cases kind : z.lo.kind = .equality
  · by_cases one : z.flags = Word.scalar (openCode (!b))
    · refine ⟨t,?_,rfl,rfl,rfl,by rw [ite_eq_left ⟨kind,.inl one⟩]; exact ptr⟩
      simp +decide [tick,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind,Kind.code,one]
    by_cases two : z.flags = Word.scalar (closedCode (!b))
    · refine ⟨t,?_,rfl,rfl,rfl,by rw [ite_eq_left ⟨kind,.inr two⟩]; exact ptr⟩
      simp +decide [tick,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind,
        Kind.code,two]
    refine ⟨t.put 0 (front (zs.map SiteData.addr)),?_,rfl,rfl,rfl,
      by rw [ite_eq_right (show ¬Matches b z from fun hit => hit.2.elim one two)];rfl⟩
    simp +decide [tick,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind,Kind.code,one,two]
  refine ⟨t.put 0 (front (zs.map SiteData.addr)),?_,rfl,rfl,rfl,
    by rw [ite_eq_right (show ¬Matches b z from fun hit => kind hit.1)];rfl⟩
  simp +decide [tick,Step.seqList,Step.exec,Store.put,ptr,rd,lk,siteRow,boundRow,t,kind_eq,kind]

private theorem walk_exec {pre post : List SiteData} (n : ℕ) (bound : pre.length ≤ n)
    (work : Worklist s.heap (pre ++ z::post))
    (head : s.reg 0 = front ((pre ++ z::post).map SiteData.addr))
    (want : Matches b z) (none : ∀ y ∈ pre, ¬ Matches b y) :
    ∃ t, (walk b n).exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = .ptr z.addr := by
  induction n generalizing s pre with
  | zero =>
    obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨_,rfl,rfl,rfl,rfl,head⟩
  | succ n ih =>
    cases pre with
    | nil =>
      obtain ⟨u,go,hp,k,c,ptr⟩ := tick_exec b (z:=z) (zs:=post) work head
      rw [ite_eq_left want] at ptr
      obtain ⟨t,run,eq,key,copy,done⟩ := ih (pre:=[]) (s:=u) (Nat.zero_le _)
        (by rw [hp];exact work) ptr none
      exact ⟨t,Step.exec_seq go run,eq.trans hp,key.trans k,copy.trans c,done⟩
    | cons q pre =>
      obtain ⟨u,go,hp,k,c,ptr⟩ :=
        tick_exec b (z:=q) (zs:=pre ++ z::post) work head
      rw [ite_eq_right (none q List.mem_cons_self)] at ptr
      obtain ⟨t,run,eq,key,copy,done⟩ := ih (pre:=pre) (s:=u) (Nat.le_of_succ_le_succ bound)
        (by rw [hp];exact work.2) ptr (fun y m => none y (.tail q m))
      exact ⟨t,Step.exec_seq go run,eq.trans hp,key.trans k,copy.trans c,done⟩

theorem first_exists (exists_ : ∃ z ∈ zs, Matches b z) : ∃ z, First b zs z := by
  induction zs with
  | nil => simp at exists_
  | cons z zs ih =>
    by_cases hit : Matches b z
    · exact ⟨z,[],zs,rfl,hit,by simp⟩
    obtain ⟨y,my,ok⟩ := exists_
    obtain ⟨w,pre,post,eq,want,no⟩ := ih
      ⟨y,(List.mem_cons.mp my).resolve_left (fun e => hit (e ▸ ok)),ok⟩
    refine ⟨w,z::pre,post,congrArg (z :: ·) eq,want,?_⟩
    intro q mq
    rcases List.mem_cons.mp mq with rfl|k
    · exact hit
    exact no q k

def slots : Fin 8 ↪ Fin R_tp where
  toFun i := high (Fin.castLE (by decide : 8 ≤ 32) i)
  inj' := fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

def routine (side : Bool) := (walk side 24).toRoutine 0

theorem runs (work : Worklist s.heap zs) (head : s.reg 0 = front (zs.map SiteData.addr))
    (small : zs.length ≤ 24) (first : First b zs z) :
    ∃ t, (routine b).Runs s t 408 s.size ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = .ptr z.addr := by
  obtain ⟨pre,post,rfl,hit,none⟩ := first
  simp only [List.length_append,List.length_cons] at small
  obtain ⟨t,go,result⟩ := walk_exec 24 (by omega) work head hit none
  have cost : (walk b 24).cost = 408 ∧ (walk b 24).allocs = 0 := by cases b <;> decide
  have run := (Step.sound _ 0 go).1
  rw [cost.1,cost.2,Nat.add_zero] at run
  exact ⟨t,run,result⟩

end FindCrossing

def seekCrossing (side : Bool) := RegisterMap.program (FindCrossing.routine side) FindCrossing.slots

end DCH.Unified.Merger.PhysMergerFinal.Start

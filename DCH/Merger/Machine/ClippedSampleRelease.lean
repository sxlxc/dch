module

public import DCH.Merger.Machine.ClippedSampleStack
public import DCH.Merger.Machine.BridgeBypassRelease
import Mathlib.Tactic

/-! Reclaim a reverse stream of temporary sampled rows. The retained
subsequence already has backward links. Looking at the two current
pointers suffices to decide which rows to release. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Capture
open scoped Classical

def reclaimTest : Code := .branch (.equal 171 5) (set 170 0) (set 170 1)
def reclaimNext : Code := .seq (assign (.copy 172 171)) reclaimTest
def reclaimOne : Routine R F := .seq 5 ((load 171 7 172 : Code).code 5) <|
  .seq 5 (.branch (.equal 171 164) ((load 164 1 164 : Code).code 5) (releaseAt 171)) (reclaimNext.code 5)
def reclaimLoop : Routine R F := .repeatWhile (.less 19 170) 5 reclaimOne
def reclaimCost (n : ℕ) := ((load 171 7 172 : Code).cost+1+(max (load 164 1 164 : Code).cost 1+1)+1+reclaimNext.cost+2)*n+1

private theorem reclaim_test (s : Mem) :
    reclaimTest.exec s=some (s.put 170 (.scalar (if s.reg 171=s.reg 5 then 0 else 1))) := by
  by_cases h : s.reg 171=s.reg 5 <;> simp [reclaimTest,Script.exec,Comparison.target,h,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem reclaim_next (s : Mem) {w} (nxt : s.reg 172=w) (nil_ : s.reg 5=.nil) :
    reclaimNext.exec s=some ((s.put 171 w).put 170 (.scalar (if w=.nil then 0 else 1))) := by
  have copy : (assign (.copy 172 171) : Code).exec s=some (s.put 171 w) := by
    change some (s.put 171 (s.reg 172))=_;rw [nxt]
  simp only [reclaimNext,Script.exec,copy,Option.bind_some,reclaim_test]
  simp only [Store.put,Function.update_self,Function.update_of_ne (show (5 : Reg)≠171 by decide),nil_]

def garbage (raw kept : List ℕ) := raw.filter (· ∉kept)

theorem reclaim_loop (s : Mem) (raw kept : List ℕ) (end_ : Word) (sub : kept.Sublist raw)
    (rows : Links s.heap 7 raw .nil) (saved : Links s.heap 1 kept end_) (nd : raw.Nodup) (outside : ∀i∈raw,Word.ptr i≠end_)
    (cur : s.reg 171=nextAt raw .nil) (ptr : s.reg 164=nextAt kept end_) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (flag : s.reg 170=.scalar (if s.reg 171=.nil then 0 else 1)) :
    ∃t,reclaimLoop.Runs s t (reclaimCost raw.length) s.size ∧ t.heap=eraseAll s.heap (garbage raw kept) ∧
      t.reg 164=end_ ∧ ∀j : Reg,j.val<160 → t.reg j=s.reg j := by
  induction sub generalizing s with
  | slnil =>
    have off : (Comparison.less 19 170).target s=some false := by norm_num [Comparison.target,zero,flag,cur,nextAt]
    exact ⟨s,by simpa [reclaimLoop,reclaimCost] using (Routine.while_done (body:=reclaimOne) (reg:=5) off),rfl,ptr,fun _ _ => rfl⟩
  | @cons kept raw a sub ih =>
    have on_ : (Comparison.less 19 170).target s=some true := by norm_num [Comparison.target,zero,flag,cur,nextAt]
    let x := s.put 172 (nextAt raw .nil)
    let y : Mem := {x with heap:=s.heap.erase a}
    let z := (y.put 171 (nextAt raw .nil)).put 170 (.scalar (if nextAt raw .nil=.nil then 0 else 1))
    have fetch_ : (load 171 7 172 : Code).exec s=some x := read_exec cur rows.1
    have alive := Finmap.mem_of_lookup_eq_some (fetch rows.1).choose_spec.1
    have fresh := (List.nodup_cons.mp nd).1
    have ne : Word.ptr a≠nextAt kept end_ := by
      cases kept with
      | nil => exact outside a List.mem_cons_self
      | cons p ps => intro e;exact fresh ((Word.ptr.inj e) ▸ sub.subset List.mem_cons_self)
    have different : (Comparison.equal 171 164).target x=some false := by
      simp [Comparison.target,show x.reg 171=.ptr a from cur,show x.reg 164=nextAt kept end_ from ptr,ne]
    have drop_ : (releaseAt 171).Runs x y 1 x.size := release_at x 171 cur alive
    have next := reclaim_next y (show y.reg 172=nextAt raw .nil from rfl) nil_
    have step := Routine.seq_runs 5 ((load 171 7 172 : Code).sound 5 fetch_).1 (Routine.seq_runs 5
      (Routine.branch_runs (P:=(load 164 1 164 : Code).code 5) different drop_) (reclaimNext.sound 5 next).1)
    have sz : z.size≤s.size := by change (s.heap.erase a).keys.card≤s.heap.keys.card;rw [Finmap.keys_erase];exact Finset.card_erase_le
    have zreg (j : Reg) (h : j.val<160) : z.reg j=s.reg j := by
      have off (i : Reg) (high : 160 ≤ i.val) : j≠i := fun eq => (h.trans_le high).ne (congrArg Fin.val eq)
      exact (Function.update_of_ne (off 170 (by decide)) ..).trans ((Function.update_of_ne (off 171 (by decide)) ..).trans (Function.update_of_ne (off 172 (by decide)) ..))
    obtain ⟨t,rest,heap,port,regs⟩ := ih z (rows.2.erase fresh) (saved.erase (fun m => fresh (sub.subset m)))
      (List.nodup_cons.mp nd).2 (fun i m => outside i (.tail _ m)) rfl ptr nil_ zero rfl
    have all_ := Routine.while_step on_ (show reclaimOne.Runs s z _ _ from step) rest
    refine ⟨t,all_.mono ?_ ?_,?_,port,fun j h => (regs j h).trans (zreg j h)⟩
    · simp only [reclaimCost,List.length_cons,Nat.mul_add,Nat.mul_one];omega
    · have hx : x.size=s.size := rfl
      have hy : y.size=z.size := rfl
      omega
    · rw [show z.heap=s.heap.erase a from rfl] at heap
      simpa [garbage,show a∉kept from fun m => fresh (sub.subset m),eraseAll] using heap
  | @cons_cons kept raw a sub ih =>
    have on_ : (Comparison.less 19 170).target s=some true := by norm_num [Comparison.target,zero,flag,cur,nextAt]
    let x := s.put 172 (nextAt raw .nil)
    let y := x.put 164 (nextAt kept end_)
    let z := (y.put 171 (nextAt raw .nil)).put 170 (.scalar (if nextAt raw .nil=.nil then 0 else 1))
    have fetch_ : (load 171 7 172 : Code).exec s=some x := read_exec cur rows.1
    have same : (Comparison.equal 171 164).target x=some true := by
      simp [Comparison.target,show x.reg 171=.ptr a from cur,show x.reg 164=.ptr a from ptr]
    have stay : (load 164 1 164 : Code).exec x=some y := read_exec ptr saved.1
    have next := reclaim_next y (show y.reg 172=nextAt raw .nil from rfl) nil_
    have step := Routine.seq_runs 5 ((load 171 7 172 : Code).sound 5 fetch_).1 (Routine.seq_runs 5
      (Routine.branch_runs (Q:=releaseAt 171) same ((load 164 1 164 : Code).sound 5 stay).1) (reclaimNext.sound 5 next).1)
    have low (j : Reg) (bound : j.val<160) : z.reg j=s.reg j := by
      have off (i : Reg) (high : 160 ≤ i.val) : j≠i := fun eq => (bound.trans_le high).ne (congrArg Fin.val eq)
      exact (Function.update_of_ne (off 170 (by decide)) ..).trans ((Function.update_of_ne (off 171 (by decide)) ..).trans
        ((Function.update_of_ne (off 164 (by decide)) ..).trans (Function.update_of_ne (off 172 (by decide)) ..)))
    obtain ⟨t,rest,heap,port,regs⟩ := ih z rows.2 saved.2 (List.nodup_cons.mp nd).2
      (fun i m => outside i (.tail _ m)) rfl rfl nil_ zero rfl
    have all_ := Routine.while_step on_ (show reclaimOne.Runs s z _ _ from step) rest
    refine ⟨t,all_.mono ?_ (by change max (max s.size (max s.size (max (max s.size s.size) s.size))) (max s.size s.size)≤_;simp),?_,port,fun j h => (regs j h).trans (low j h)⟩
    · simp only [reclaimCost,List.length_cons,Nat.mul_add,Nat.mul_one];omega
    · have eq : garbage (a::raw) (a::kept)=garbage raw kept := by
        simp only [garbage,List.filter_cons,List.mem_cons_self,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
        apply List.filter_congr
        intro i m
        have ne : i≠a := fun e => (List.nodup_cons.mp nd).1 (e ▸ m)
        simp [List.mem_cons,ne]
      rw [eq];exact heap

def reclaimStart (raw : Reg) (useTip : Bool) : Code :=
  .seq (assign (.copy raw 171)) <| .seq (if useTip then .skip else assign (.clear 164)) reclaimTest

def reclaim (raw : Reg) (useTip : Bool) : Routine R F := .seq 5 ((reclaimStart raw useTip).code 5) reclaimLoop

theorem reclaim_rows (s : Mem) (src : Reg) (useTip : Bool) (raw kept : List ℕ) (fallback : Word) (sub : kept.Sublist raw)
    (rows : Links s.heap 7 raw .nil) (saved : Links s.heap 1 kept fallback) (nd : raw.Nodup) (outside : ∀i∈raw,Word.ptr i≠fallback)
    (port : s.reg src=nextAt raw .nil) (tip : (if useTip then s.reg 164 else .nil)=nextAt kept fallback)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,(reclaim src useTip).Runs s t ((reclaimStart src useTip).cost+1+reclaimCost raw.length) s.size ∧
      t.heap=eraseAll s.heap (garbage raw kept) ∧ t.reg 164=fallback ∧ ∀j : Reg,j.val<160 → t.reg j=s.reg j := by
  let a := s.put 171 (nextAt raw .nil)
  let b := if useTip then a else a.put 164 .nil
  let u := b.put 170 (.scalar (if b.reg 171=b.reg 5 then 0 else 1))
  have move : (assign (.copy src 171) : Code).exec s=some a := by change some (s.put 171 (s.reg src))=_;rw [port]
  have reset : (if useTip then .skip else assign (.clear 164) : Code).exec a=some b := by cases useTip <;> rfl
  have start : (reclaimStart src useTip).exec s=some u := by simp only [reclaimStart,Script.exec,move,Option.bind_some,reset,reclaim_test,u]
  have heap : u.heap=s.heap := by cases useTip <;> rfl
  have low (j : Reg) (bound : j.val<160) : u.reg j=s.reg j := by
    have off (i : Reg) (high : 160 ≤ i.val) : j≠i := fun eq => (bound.trans_le high).ne (congrArg Fin.val eq)
    cases useTip <;> simp only [u,b,a,Bool.false_eq_true,↓reduceIte,Store.put,
      Function.update_of_ne (off 170 (by decide)),Function.update_of_ne (off 164 (by decide)),Function.update_of_ne (off 171 (by decide))]
  have ptr : u.reg 164=nextAt kept fallback := by cases useTip <;> exact tip
  have cur : u.reg 171=nextAt raw .nil := by cases useTip <;> rfl
  have flag : u.reg 170=.scalar (if u.reg 171=.nil then 0 else 1) := by cases useTip <;> simp [u,b,a,Store.put,Function.update,nil_]
  obtain ⟨t,rest,done_,last,hold⟩ := reclaim_loop u raw kept fallback sub (heap ▸ rows) (heap ▸ saved) nd outside cur ptr
    ((low _ (by decide)).trans nil_) ((low _ (by decide)).trans zero) flag
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨t,(Routine.seq_runs 5 ((reclaimStart src useTip).sound 5 start).1 rest).mono le_rfl (by simp [size]),
    heap ▸ done_,last,fun j lo => (hold j lo).trans (low j lo)⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup

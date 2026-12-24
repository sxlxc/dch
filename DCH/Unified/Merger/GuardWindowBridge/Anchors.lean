module

public import DCH.Unified.Merger.GuardWindow.Directory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Schedule
abbrev Entries := List BridgeCode.Saved

/-- Forward jumps supply the left chain, backward jumps the right.
Compare against the original local cursor throughout the directory scan. -/
def choose (e : BridgeCode.Saved) (l r : Word) (acc : Word × Word) : Word × Word :=
  if e.origin.point.1 < e.dest.point.1 then
    (if Word.ptr e.origin.addr = l then .ptr e.dest.addr else acc.1,acc.2)
  else (acc.1,if Word.ptr e.origin.addr = r then .ptr e.dest.addr else acc.2)

def anchors (es : Entries) (l r : Word) := es.foldl (fun a e => choose e l r a) (l,r)

def probe : Step 16 10 := .seqList [
  .read 3 0 4,.read 3 1 5,.read 3 2 7,
  .ifEq 7 8 (.ifEq 4 2 (.copy 5 11) .skip) (.ifEq 4 1 (.copy 5 10) .skip),
  .read 3 3 3]
def scan : CertRefine.Program := repeatWhileNeq 3 8 8 (probe.toRoutine 8)

def init : Step 16 10 := .seqList [
  .read 0 0 1,.read 0 1 2,.copy 1 10,.copy 2 11,.copy 9 3]

variable {s : Mem} {es : Entries}
theorem scan_runs (ls : GuardWindow.Saved.Listing s.heap (s.reg 3) es)
    (nil : s.reg 8 = .nil) :
    ∃ t, scan.Runs s t (14*es.length+1) s.size ∧ t.heap = s.heap ∧
      (t.reg 10,t.reg 11) = es.foldl (fun a e => choose e (s.reg 1) (s.reg 2) a)
        (s.reg 10,s.reg 11) ∧ t.reg 0 = s.reg 0 ∧ t.reg 6 = s.reg 6 ∧
      t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 := by
  induction es generalizing s with
  | nil =>
    exact ⟨s,whileNeq_done (Eq.trans ls nil.symm),rfl,rfl,rfl,rfl,nil,rfl⟩
  | cons e es ih =>
    obtain ⟨cur,r,d,lk,x,y,sign,dir,tail⟩ := ls
    let u := ((s.put 4 (.ptr e.origin.addr)).put 5 (.ptr e.dest.addr)).put 7 (r 2)
    let v := if d then
        if Word.ptr e.origin.addr = s.reg 1 then u.put 10 (.ptr e.dest.addr) else u
      else if Word.ptr e.origin.addr = s.reg 2 then u.put 11 (.ptr e.dest.addr) else u
    let w := v.put 3 (r 3)
    have ev : probe.exec s = some w := by
      cases d <;> simp +decide [probe,Step.seqList,Step.exec,Store.put,nil,cur,lk,x,y,sign,w,v,u]
      all_goals split_ifs <;> simp +decide [cur,lk]
    have ch : (w.reg 10,w.reg 11) = choose e (s.reg 1) (s.reg 2) (s.reg 10,s.reg 11) := by
      cases d
      · have gt : e.dest.point.1 < e.origin.point.1 := dir
        simp [choose,gt.not_gt,w,v];split <;> simp +decide [u,Store.put]
      have lt : e.origin.point.1 < e.dest.point.1 := dir
      simp [choose,lt,w,v];split <;> simp +decide [u,Store.put]
    have same (i : Fin 16) (m : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 8 ∨ i = 9) :
        w.reg i = s.reg i := by
      unfold w v u
      split_ifs <;> simp [Store.put,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,
        show i ≠ 7 by omega,show i ≠ 10 by omega,show i ≠ 11 by omega]
    have heap : w.heap = s.heap := by unfold w v u;split_ifs <;> rfl
    obtain ⟨t,go,h,out,a,b,n,k⟩ := ih (s:=w) (by rw [heap,show w.reg 3 = r 3 by simp [w,Store.put]];exact tail) ((same _ (by decide)).trans nil)
    have ne : s.reg 3 ≠ s.reg 8 := by simp [cur,nil]
    have size : w.size = s.size := congrArg (fun h => h.keys.card) heap
    refine ⟨t,(whileNeq_step ne (Step.sound _ 8 ev).1 go).mono ?_ ?_,h.trans heap,?_,
      a.trans (same _ (by decide)),b.trans (same _ (by decide)),n,k.trans (same _ (by decide))⟩
    · change 11+2+_ ≤ _;rw [List.length_cons];omega
    · change max (max s.size s.size) (max w.size w.size) ≤ _;omega
    rw [out,ch,same 1 (by decide),same 2 (by decide),List.foldl_cons]

end Schedule

end DCH.Unified.Merger.GuardWindowBridge

module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr)
namespace Scan

/-- At an exhausted ray the last cache gives the vertical wall. Otherwise
use the locator's cut or the incident edge on the side of approach. -/
def resolve (back : Bool) : Splitter.Micro := .seqList [
  .clear 10,.read 3 2 11,
  .ifEq 2 10 (.seqList [
    .read 3 7 14,
    .ifEq 14 10
      (.seqList [.read 3 (if back then 1 else 3) 15,
        .read 15 2 12,if back then .skip else .seqList [.copy 11 16,.copy 12 11,.copy 16 12]])
      (.seqList [.read 14 0 11,.read 14 1 12])]) (.seq (.clear 14) (.clear 12))]

inductive Hit (h : Heap) (back : Bool) : Word → Word → Loc → Option Loc → Prop
  | wall {v a} (last : h.lookup a.addr = some v) (cache : v 2 = .ptr a.cache) :
      Hit h back (.ptr a.addr) (.scalar 1) a none
  | edge {a b x y r d}
      (loc : h.lookup x.addr = some r) (cache : r 2 = .ptr x.cache) (uncut : r 7 = .nil)
      (next : r (if back then 1 else 3) = .ptr y.addr)
      (other : h.lookup y.addr = some d) (pay : d 2 = .ptr y.cache)
      (order : (a,b) = if back then (x,y) else (y,x)) :
      Hit h back (.ptr x.addr) .nil a (some b)
  | cut {i r c before tail}
      (loc : h.lookup i = some r) (owner : r 7 = .ptr c.addr)
      (row : h.lookup c.addr = some (cutRow c before tail)) :
      Hit h back (.ptr i) .nil c.left (some c.right)

variable {s : Splitter.Mem} {back : Bool} {a : Loc} {b : Option Loc}

theorem Hit.mono {h g : Heap} {i bit : Word} (hit : Hit h back i bit a b)
    (inc : Seed.Contains h g) : Hit g back i bit a b := by
  cases hit with
  | wall lk m => exact .wall (inc _ _ lk) m
  | edge lk m u n d v o => exact .edge (inc _ _ lk) m u n (inc _ _ d) v o
  | cut r o c => exact .cut (inc _ _ r) o (inc _ _ c)

def routing : Word → Option ℕ
  | .ptr i => some i
  | _ => none

theorem resolve_runs {i bit : Word} (pos : s.reg 3 = i) (flag : s.reg 2 = bit)
    (hit : Hit s.heap back i bit a b) :
    ∃ t, ((resolve back).toRoutine 27).Runs s t 25 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 11 = .ptr a.cache ∧
      t.reg 12 = optPtr (b.map Loc.cache) ∧ t.reg 14 = optPtr (routing (t.reg 14)) := by
  suffices ∃ t, (resolve back).exec s = some t ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 11 = .ptr a.cache ∧
      t.reg 12 = optPtr (b.map Loc.cache) ∧ t.reg 14 = optPtr (routing (t.reg 14)) by
    obtain ⟨t,ev,out⟩ := this
    exact ⟨t,(Step.sound _ _ ev).1.mono (by cases back <;> decide) (by cases back <;> exact le_rfl),out⟩
  cases hit with
  | wall lk m =>
    simp +decide [resolve,routing,Step.seqList,Step.exec,Store.put,pos,flag,lk,m,optPtr]
  | edge lk m u n d v o =>
    cases back <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] at o n <;>
      obtain ⟨rfl,rfl⟩ := o <;>
      simp +decide [resolve,routing,Step.seqList,Step.exec,Store.put,pos,flag,lk,m,u,n,d,v,optPtr]
  | cut r o c =>
    simp +decide [resolve,routing,Step.seqList,Step.exec,Store.put,pos,flag,r,o,c,optPtr,cutRow]

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase

module

public import DCH.Hull.ChartGroupNativeCopy
import Mathlib.Tactic

/-! Load root field 2 and advance along field 0 once per retired slot, without modifying the slot list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

structure Held (s t : Registers) : Prop where
  result : t.reg 4=s.reg 4
  save : t.reg 5=s.reg 5
  out : t.reg 6=s.reg 6
  limit : t.reg 20=s.reg 20
  log : t.reg 23=s.reg 23
  leaf : t.reg 22=s.reg 22

theorem Held.trans (a : Held s t) (b : Held t u) : Held s u :=
  ⟨b.result.trans a.result,b.save.trans a.save,b.out.trans a.out,
   b.limit.trans a.limit,b.log.trans a.log,b.leaf.trans a.leaf⟩

theorem Kept.held (a : Kept s t) : Held s t := ⟨a.result,a.save,a.out,a.limit,a.log,a.leaf⟩

def flagAt (r : Fin 24) : Fragment := .seq (assign (.copy r 12)) checkRank

def flagged (r : Fin 24) (s : Registers) := marked (s.put 12 (s.reg r))

theorem flagAt_runs (s : Registers) (r : Fin 24) (limit : s.reg 20=.nil) :
    let t := flagged r s
    ((flagAt r).code 11).Runs s t 6 s.size ∧ t.heap=s.heap ∧ Kept s t ∧
      active.target t=some (decide (s.reg r≠.nil)) := by
  have ev : (flagAt r).exec s=some (flagged r s) := by
    simp [flagAt,assign,Script.exec,Atom.exec,Assignment.eval,mark_ok,flagged]
  have test : Test (flagged r s) := ⟨limit,rfl,rfl⟩
  exact ⟨((flagAt r).sound 11 ev).1,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,test.ok⟩

def openSlot : Fragment := ops [.read 3 2 8,.read 3 0 3]
def slotRows : Controller := .seq 11 (openSlot.code 11) (.seq 11 readRoot ((flagAt 3).code 11))
def slotsLoop : Controller := .repeatWhile active 11 slotRows

theorem slotRows_runs (s : Registers) (limit : s.reg 20=.nil)
    (src : Rank d s.heap (s.reg 3) (l::bs)) (stk : Stream d s.heap (s.reg 2) acc) :
    let ps := UpperChain l.lines
    ∃t,slotRows.Runs s t (19*ps.length+21) (s.size+ps.length) ∧ Extends s.heap t.heap ∧
      Held s t ∧ Stream d t.heap (t.reg 2) (ps.reverse++acc) ∧ Rank d t.heap (t.reg 3) bs ∧
      active.target t=some (decide (t.reg 3≠.nil)) := by
  obtain ⟨a,v,ptr,rd,root,tail⟩ := src
  let u := (s.put 8 (v 2)).put 3 (v 0)
  have ev : openSlot.exec s=some u := by
    simp [openSlot,ops,Script.exec,Atom.exec,ptr,rd,Store.put,u]
  have held : Held s u := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,run,ext,keep,out⟩ := readRoot_runs u limit root stk
  obtain ⟨back,_,save,ok⟩ := flagAt_runs t 3 (keep.limit.trans limit)
  have both := Routine.seq_runs 11 (openSlot.sound 11 ev).1 (Routine.seq_runs 11 run back)
  refine ⟨flagged 3 t,both.mono ?_ (max_le (Nat.le_add_right ..)
    (max_le le_rfl run.output_size)),ext,held.trans (keep.held.trans save.held),out,?_,ok⟩
  · rw [show openSlot.cost=4 from rfl];omega
  · rw [save.rank,keep.rank];exact tail.more ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

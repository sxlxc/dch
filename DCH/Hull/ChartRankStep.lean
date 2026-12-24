module

public import DCH.Hull.ChartRankSchedule
import Mathlib.Tactic

/-! Rank scheduling with reusable registers. Port eight returns the
selected slot and the remaining ports are ready for the next operation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

open Outer Catalog
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {d e : Slot.Table (epochHeight j)}

abbrev Work := PointerMachine.Store ((12+3)+1) 6
abbrev Program := Routine ((12+3)+1) 6

def save : Script ((12+3)+1) 6 := assign (.copy 5 15)
def resume : Script ((12+3)+1) 6 := ops [
  .assignment (.copy 5 8),.assignment (.copy 15 5),
  .assignment (.copy 7 10),.assignment (.copy 6 14)]

def next (s : Work) : Work :=
  (((s.put 8 (s.reg 5)).put 5 (s.reg 15)).put 10 (s.reg 7)).put 14 (s.reg 6)

def step : Program := .seq 0 (save.code 0) (.seq 0 (schedule.bank 1) (resume.code 0))

structure State (a : Tagged hs hp j) (d : Slot.Table (epochHeight j)) (ids : List ℕ)
    (s : Work) (m : Rows 6) : Prop where
  ready : Slot.Gate.Entry a d ids s.base m
  space : m.keys.card≤2*a.data.count

theorem State.initial (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D) (j : ℕ)
    (s : Work) (level : Header.Level (s.reg 5) j) (root : s.reg 10=.nil)
    (stack : s.reg 12=.nil) (count : s.reg 13=.nil) (release : s.reg 14=.nil) :
    State (Tagged.init hs hp j).ret (Slot.Table.empty _) [] s ∅ := by
  refine ⟨Slot.Gate.Entry.initial hs hp j s.base level root stack count release,?_⟩
  simp

theorem step_runs (a : Tagged hs hp j) (p : Point) (big room fresh)
    (s : Work) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ok : State a d ids s m) :
    let b := (a.add p big room fresh).ret
    ∃t z js e r,step.Runs s t (215*(j+1)) (s.size+2) ∧
      t.heap=z ∪ frame ∧ z.Disjoint frame ∧ State b e js t z ∧ Payloads d ids m z ∧
      d.Extends e ∧ e.Known r ∧ t.reg 8=.ptr (e.addr r) ∧
      (plan (degree j) a.data.frame.epoch.head.ranks).retired++
        a.data.frame.epoch.head.free=r::b.data.frame.epoch.head.free ∧
      b.data.frame.epoch.head.ranks=(plan (degree j) a.data.frame.epoch.head.ranks).finish r := by
  let u := s.put 15 (s.reg 5)
  have ev : save.exec s=some u := by simp [save,assign,Script.exec,Atom.exec,Assignment.eval,u]
  have entry : Slot.Gate.Entry a d ids u.base m :=
    ⟨ok.ready.root,ok.ready.level,ok.ready.pool,ok.ready.rank,ok.ready.separated,ok.ready.release⟩
  obtain ⟨v,z,js,e,r,run,heap,away,f,held⟩ := schedule_runs a p big room fresh u.base eq dis entry
  let w := v.extend u.extra
  have ev' : resume.exec w=some (next w) := by
    simp [resume,ops,Script.exec,Atom.exec,Assignment.eval,next,Store.put]
  have saved : w.reg 15=s.reg 5 := by
    change (v.extend u.extra).reg (Fin.natAdd (12+3) (0:Fin 1))=s.reg 5
    simp only [Store.extend,Fin.addCases_right];rfl
  have bank := schedule.bank_runs u.extra run
  rw [Store.extend_base] at bank

  have both := Routine.seq_runs 0 (save.sound 0 ev).1
    (Routine.seq_runs 0 bank (resume.sound 0 ev').1)
  refine ⟨next w,z,js,e,r,both.mono ?_ ?_,heap,away,⟨⟨f.head,?_,f.pool,f.rank,f.separate,
    f.release⟩,?_⟩,held,f.more,f.known,f.live,f.pick,f.ranks⟩
  · change 1+1+(214*(j+1)+1+8)≤_
    omega
  · exact max_le (by omega) (max_le le_rfl bank.output_size)
  · change Header.Level (w.reg 15) j
    rw [saved];exact ok.ready.level
  · have count : (a.add p big room fresh).ret.data.count=a.data.count+1 :=
      (a.data.frame.add p big room fresh).count
    have := f.more.upper
    have := f.bound
    have := ok.space
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks

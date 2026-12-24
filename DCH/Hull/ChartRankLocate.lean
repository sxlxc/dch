module

public import DCH.Hull.ChartRankWalk
import Mathlib.Tactic

/-! Compute the degree from the saved level and retain the rank-list
root for the merge and reuse passes. -/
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

def beginWalk : Text := ops [.assignment (.clear 0),.assignment (.clear 1),.assignment (.copy 10 11)]
def locate : Code := .seq 0 parameters (.seq 0 (beginWalk.code 0) walk)

structure Cut (t : Mem) (ids : List ℕ) (n : ℕ) (j : ℕ) : Prop where
  current : t.reg 10=front (ids.drop n) .nil
  previous : t.reg 1=back (ids.take n) .nil
  original : t.reg 11=front ids .nil
  one : t.reg 3=.scalar 1
  bits : t.reg 4=.scalar (degreeLog j)
  exponent : t.reg 5=.scalar j
  degree_ : t.reg 6=.scalar (degree j)
  width : t.reg 7=.scalar (rankBudget j)
  blank : t.reg 9=.nil

theorem locate_runs (s : Mem) (tab : Table addr s.heap ids bs)
    (head : s.reg 10=front ids .nil) (level : Header.Level (s.reg 5) j) (big : 256≤j) :
    let n := (plan (degree j) bs).levels
    ∃t,locate.Runs s t (48*(j+1)+10*n+19) s.size ∧ t.heap=s.heap ∧ Cut t ids n j := by
  obtain ⟨u,run,heap,val,ptr,_⟩ := parameters_runs s level big
  let a := ((u.put 0 .nil).put 1 .nil).put 11 (u.reg 10)
  have ev : beginWalk.exec u=some a := by
    simp [beginWalk,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  have c : Cursor a (degree j) ids .nil := ⟨rfl,rfl,val.full,val.blank,ptr.trans head⟩
  have sub : Table addr a.heap ids bs := by change Table addr u.heap ids bs;rw [heap];exact tab
  obtain ⟨t,scan,kept,here,prev⟩ := walk_runs sub c
  have full := Routine.seq_runs 0 run (Routine.seq_runs 0 (beginWalk.sound 0 ev).1 scan)
  have sz : u.size=s.size := by simp [Store.size,heap]
  refine ⟨t,full.mono ?_ (max_le le_rfl (max_le sz.le sz.le)),kept.1.trans heap,here,prev,
    (kept.2 11 (by decide) (by decide)).trans (ptr.trans head),
    (kept.2 3 (by decide) (by decide)).trans val.one,
    (kept.2 4 (by decide) (by decide)).trans val.bits,
    (kept.2 5 (by decide) (by decide)).trans val.exponent,
    (kept.2 6 (by decide) (by decide)).trans val.group,
    (kept.2 7 (by decide) (by decide)).trans val.ranks,
    (kept.2 9 (by decide) (by decide)).trans val.blank⟩
  change 48*(j+1)+1+(6+1+(10*(plan (degree j) bs).levels+11))≤_
  omega

theorem levels_le (g : ℕ) (bs : Buckets (Route h)) :
    (plan g bs).levels≤bs.length := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [plan,List.length_cons]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks

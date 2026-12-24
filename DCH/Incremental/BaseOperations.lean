module

public import DCH.Incremental.BaseImage
import Mathlib.Tactic

/-! Common update contract of the secondary base. External records have
exactly the same addresses and contents after an insertion or deletion. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine
open InputRows (Mem)
open scoped Classical

def edit (erase : Bool) := if erase then rebuild else insertPoint
def edited (erase : Bool) (p : Point) (S : Finset Point) := if erase then S.erase p else insert p S
def legal (erase : Bool) (p : Point) (S : Finset Point) := if erase then p∈S else p∉S

def editCost (erase : Bool) (n : ℕ) := (if erase then deleteRate*(1+n) else TrackedChain.rate+11)*logBudget n

theorem edit_runs {s : Mem} (v : Image) (old : Stored s.heap v) (erase : Bool) (p : Point) (ok : legal erase p v.points)
    (root : s.reg 0=v.root) (head : s.reg 26=v.head) (zero : s.reg 29=.nil) (list : s.reg 30=v.list)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ t w k,(edit erase).Runs s t k (s.size+7+6*v.points.card) ∧ Stored t.heap w ∧
      w.points=edited erase p v.points ∧ Frame s t v.rows w.rows ∧
      t.reg 0=w.root ∧ t.reg 26=w.head ∧ t.reg 30=w.list ∧ k+w.credit≤v.credit+editCost erase v.points.card := by
  have rep := old.restore root head zero list
  have size : v.points.card=v.inputs.length := points_card old.input
  cases erase with
  | false =>
    obtain ⟨t,a,d,k,run,base,len,keys,hold,time⟩ := insert_runs rep p ok x y
    let w : Image := ⟨⟨a,p⟩::v.inputs,d⟩
    have compact := old.compact;change v.chart.rows.length≤6*v.inputs.length at compact
    refine ⟨t,w,k,run.mono le_rfl (by omega),base.stored (by simp;omega),InputRows.points_cons ..,
      ⟨hold,keys⟩,base.chart.root,base.chart.head,base.first,?_⟩
    simpa only [w,Image.credit,Image.points,InputRows.points_cons,editCost,Bool.false_eq_true,ite_false] using time
  | true =>
    obtain ⟨t,kept,d,k,run,base,pts,frame,len,time⟩ := delete_runs rep p old.compact x y
    refine ⟨t,⟨kept,d⟩,k,run.mono le_rfl (by omega),base.stored len,pts,frame,base.chart.root,base.chart.head,base.first,?_⟩
    change k+d.credit (InputRows.points kept)≤_+editCost true v.points.card
    rw [editCost,size]
    exact time.trans (Nat.le_add_left ..)

end DCH.Incremental.ResidentBase

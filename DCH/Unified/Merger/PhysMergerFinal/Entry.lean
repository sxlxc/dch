module

public import DCH.Unified.Merger.SpineFront.FrontRun
public import DCH.Unified.Merger.PhysMergerFinal.Ready
import Mathlib.Tactic

/-! The first part of a physical merger edit, from public registers to the
detached queue. Both neighboring locators are preserved for use by the
second stage, along with the extracted list head. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Entry
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Name Split volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

abbrev Width := (140 + R_win) + 124

theorem room : R_core ≤ Width := DisjointCoreWindow.width.trans (by unfold Width; omega)

/-- Take the locator and root from public ports 0 and 9. Leave the
packet in port 1. The routine accepts arbitrary other registers. -/
def enter (flip : Bool) : Routine Width 10 :=
  .seq (arg 19) (rCopy (arg 0) (arg 2))
    (.seq (arg 19) (rCopy (arg 9) (arg 31))
      (spineFrontRoutine flip))

def loaded (s : FrontMem) :=
  (s.put (arg 2) (s.reg (arg 0))).put (arg 31) (s.reg (arg 9))

/-- The detached queue, the caller frame and both cursor addresses. -/
def Opened (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : FrontMem) : Prop :=
  ∃ owned ext x data a lo hi rows l r u' vs,
    PostFront root I J K G u u' b flip p xs h f (loaded s) t
      owned ext x data a lo hi rows l r vs ∧
    t.reg (arg 126) = .ptr lo.addr ∧ t.reg (arg 127) = .ptr hi.addr

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : FrontMem}

theorem enter_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 0) = .ptr (u p)) (top : s.reg (arg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t, (enter flip).Runs s t (workFront flip xs + 4) (frontPeak I xs f) ∧
      Opened root I J K G u b flip p xs h f s t := by
  let v := s.put (arg 2) (s.reg (arg 0))
  have one := rCopy_runs s (arg 0) (arg 2)
  have two : (rCopy (arg 9) (arg 31)).Runs v (loaded s) 1 v.size := by
    have eq : v.reg (arg 9) = s.reg (arg 9) := by simp +decide [v,Store.put]
    have go := rCopy_runs v (arg 9) (arg 31)
    rw [eq] at go
    exact go
  have loc : (loaded s).reg (arg 2) = .ptr (u p) := by
    simp +decide [loaded,Store.put,ptr]
  have header : (loaded s).reg (arg 31) = .ptr root := by simp [loaded,Store.put,top]
  have packet : (loaded s).reg (arg 1) = s.reg (arg 1) := by simp +decide [loaded,Store.put]
  obtain ⟨mid,owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,go,post,west,east⟩ :=
    spineFront_ports (s:=loaded s) rep edit guards sp loc header dir (packet.symm ▸ pkt)
  have run := Routine.seq_runs (arg 19) one (Routine.seq_runs (arg 19) two go)
  have bound : s.size ≤ frontPeak I xs f := go.input_size
  exact ⟨mid,run.mono (by omega) (max_le bound (max_le bound le_rfl)),
    owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,post,west,east⟩

theorem ready_runs (rep : Ready D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (arg 0) = .ptr (u p)) (top : s.reg (arg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t, (enter flip).Runs s t (workFront flip xs + 4) (frontPeak I xs f) ∧
      Opened root I J K G u b flip p xs h f s t :=
  enter_runs rep.rep edit (rep.edit edit) sp ptr top dir pkt

/-- Pure deletion requires no new-point guards or input packet cells. -/
theorem delete_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p [] J G false)
    (sp : Split s.heap h f) (ptr : s.reg (arg 0) = .ptr (u p)) (top : s.reg (arg 9) = .ptr root)
    (dir : DirStored10 D f I.points) (nil : s.reg (arg 1) = .nil) :
    ∃ t, (enter false).Runs s t (workFront false [] + 4) (frontPeak I [] f) ∧
      Opened root I J K G u b false p [] h f s t := by
  have ds : DirStored10 D f (I.points ∪ ([] : List Point).toFinset) := by simpa using dir
  exact enter_runs rep edit (deletion_guards edit) sp ptr top ds (supplied_replace ds (ids:=[]) nil)

end DCH.Unified.Merger.PhysMergerFinal.Entry

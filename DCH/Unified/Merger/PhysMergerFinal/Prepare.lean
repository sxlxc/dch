module
public import DCH.Unified.Merger.PhysMergerFinal.SetCursors
public import DCH.Unified.Merger.TwoPhaseEngine.CursorLimit
import Mathlib.Tactic

/-! From a represented heap to an ordered queue with initialized cursors.
The pointer machine chooses the same pair of guards for every interpretation
of the worklist. Both guard searches take place after the edit. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s0 out : Memory}

structure Enclosed (w : Work root I J K G u b flip p xs h f s0 out) (t : CursorMem) where
  left : Loc
  right : Loc
  west : left ∈ w.data.lane b
  east : right ∈ w.data.lane b
  writes : Written w left right t
  bounds : ∀ᶠ τ in levels, ∀ e : Slab τ (frontSource w.post),
    (left.eval τ).1 < e.w.faces.p.point.1 ∧ e.w.faces.q.point.1 < (right.eval τ).1
  westWalk : Cursor.Walk w.ext false 17 w.lo left
  eastWalk : Cursor.Walk w.ext true 17 w.hi right

theorem Work.enclose (w : Work root I J K G u b flip p xs h f s0 out) (scratch : Fin 6 → Word) :
    ∃ t, setCursors.Runs (out.extend scratch) t 764 out.size ∧ Nonempty (Enclosed w t) := by
  obtain ⟨a,d,west,east,l,r,bounds⟩ := front_guard_walks_strict w.post
  obtain ⟨t,go,written⟩ := w.setCursors_runs west east scratch
  exact ⟨t,go,⟨a,d,l,r,written,bounds,west,east⟩⟩

def cursorArg (i : Fin 140) := Fin.castAdd 6 (reg i)
theorem cursorRoom : R_core ≤ CursorWidth := room.trans (Nat.le_add_right ..)

def prepare (flip side : Bool) : Routine CursorWidth 10 :=
  .seq (cursorArg 19) ((program flip side).bank 6) setCursors

def Pinned (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : CursorMem) :=
  ∃ out, ∃ w : Work root I J K G u b flip p xs h f s.base out, Nonempty (Enclosed w t)

def addOverhead (a : ℕ) := a + 765
abbrev fullRate := addOverhead rate

private theorem total (a n : ℕ) : a*(1+n) + 1 + 764 ≤ addOverhead a*(1+n) := by
  unfold addOverhead
  rw [Nat.add_mul];omega

/-- Every edit of a ready heap, including a tie flip, reaches this queue.
The live-space bound covers all intermediate allocations. -/
theorem prepare_runs {s : CursorMem} (rep : Ready D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (cursorArg 0) = .ptr (u p))
    (top : s.reg (cursorArg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (cursorArg 1)) flip xs) :
    let work := fullRate*(1+xs.length)
    let cap := space*(volume I + xs.length) + f.keys.card
    ∃ t, (prepare flip b).Runs s t work cap ∧ SweepAudit (prepare flip b) s t work cap ∧
      Pinned root I J K G u b flip p xs h f s t := by
  intro work cap
  obtain ⟨out,go,_,⟨w⟩⟩ := program_runs (s:=s.base) rep.rep edit (rep.edit edit) sp ptr top dir pkt
  obtain ⟨t,fill,encl⟩ := w.enclose s.extra
  have first := (program flip b).bank_runs s.extra go
  rw [Store.extend_base] at first
  have run : (prepare flip b).Runs s t work cap :=
    (Routine.seq_runs (cursorArg 19) first fill).mono (total rate xs.length) (max_le le_rfl go.output_size)
  exact ⟨_,run,sweep_audit run,out,w,encl⟩

end DCH.Unified.Merger.PhysMergerFinal.Start

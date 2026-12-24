module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.JoinedHandoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Phase Engine Fusion Dispatch

/-- Even an empty open operand carries the splitter's size credit. -/
theorem minimum_operand (x : Fragment) : 4000 ≤ walkReserve x.items x.phi := by
  have fee : 4000 ≤ fastSplitter.openPhi x.items x.phi := by
    change 4000 ≤ SplitterFast.openPhi _ _
    unfold SplitterFast.openPhi SplitterFast.sizeCredit SplitterFast.K_step
    omega
  exact (fee.trans (Nat.le_mul_of_pos_left _ rate_sp_pos)).trans (Nat.le_add_right ..)

theorem minimum_tape (js : List Job) : 8000 * js.length ≤ credit js := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    change 8000 * (js.length+1) ≤ walkReserve j.left.items j.left.phi +
      walkReserve j.right.items j.right.phi + credit js
    have := minimum_operand j.left
    have := minimum_operand j.right
    omega

variable {s u : State} {a : Phase.Queue} {f : Heap} {js : List Job} {z : SiteData}
    {xs : List SiteData} {limit rays picks k : ℕ}

theorem Engine.TapeAt.small (layout : TapeAt u a f js) (low : archiveReserve a.done < 8000) :
    js = [] ∧ saved u (cell 25) = .nil ∧ u.heap = f := by
  have len := (minimum_tape js).trans layout.transfer
  have emp : js = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨g,rows,part⟩ := layout.rows
  subst js
  generalize eq : saved u (cell 25) = w at rows
  cases rows
  exact ⟨rfl,rfl,by rw [part.eq,Finmap.empty_union]⟩

/-- A copied archive cursor cannot substitute for the packing writes. -/
theorem Engine.TapeAt.distinct (layout : TapeAt u a f js) (clean : Clean u.heap z) :
    saved u (cell 25) ≠ .ptr z.addr := by
  intro same
  obtain ⟨h,rows,part⟩ := layout.rows
  rw [same] at rows
  obtain ⟨r,read,_,_,nil⟩ := clean.transient
  cases rows with
  | @cons g k m w jobs i n j _ _ _ _ _ fn =>
    have diff : z.addr ≠ n := fun e => fn (Finmap.mem_insert.mpr (.inl e.symm))
    have lk : u.heap.lookup z.addr = some (j.a n) :=
      part.read ((Finmap.lookup_insert_of_ne _ diff).trans (Finmap.lookup_insert _))
    rw [Option.some.inj (read.symm.trans lk)] at nil
    exact Word.noConfusion (show Word.ptr n = .nil from nil)

/-- This is a lower bound on the budget demanded by the current proof
interface. The actual machine peak can be smaller. -/
theorem Phase.Valid.probe_room (ok : Phase.Valid s (z::xs) limit rays picks)
    (tag : action z = .probe z.closed ∨ action z = .reopen) :
    s.size + 6 + 1000 * (1+z.entries.length) ≤ limit := by
  have live := (ok.live .base).1
  have room : 1000 * (1+z.entries.length) ≤ fastSplitter.C * (1+z.entries.length) :=
    SplitterFast.room _
  rcases tag with h|h <;> rw [h,extraSpace] at live <;> omega

theorem Phase.Reach.from_nil (h : Phase.Reach s [] u a) : u = s ∧ a = Phase.input [] := by
  induction h with
  | base => exact ⟨rfl,rfl⟩
  | step _ _ _ _ _ ih => cases ih.2

theorem Phase.valid_nil (head : s.reg (port 0) = .nil) (nil : saved s (arg 9) = .nil) :
    Phase.Valid s [] s.size 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u b h
    rw [h.from_nil.1,nil]
  · intro u b h
    rw [h.from_nil.1,h.from_nil.2]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  · intro u _ _ _ h
    rw [h.from_nil.1,head]
  intro u z _ _ _ _ h
  cases h.from_nil.2

end DCH.Unified.Merger.DisjointCoreTwoPhase

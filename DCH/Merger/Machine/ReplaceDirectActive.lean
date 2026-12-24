module

public import DCH.Merger.Machine.ReplaceDirectTurn
public import DCH.Merger.Machine.ReplaceStartInside

import Mathlib.Tactic

/-! Select the edited side of a single resident merger. The state retains the same source addresses under either orientation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

structure Active (I : Inputs) where
  side : Bool
  fixed : Finset Point
  model : Model I side fixed

namespace Active
variable (w : Active I)

def Valid := w.model.Valid
def loc := w.model.loc
def read := w.model.read
def locators := w.model.locators
def size := w.model.size
def phi := w.model.phi
def source := w.model.source

end Active

inductive Select (w : Active I) : (d : Bool) → {X : Finset Point} → Model I d X → ℕ → Prop where
  | same : Select w w.side w.model 1
  | swap {z : Model I (!w.side) (I.side w.side).toFinset} {n : ℕ}
      (roots : Model.Turn I w.side w.model z n) : Select w (!w.side) z (1+n)

variable {X : Finset Point} {v : Model I d X} {w : Active I} {elapsed : ℕ}

theorem Select.correct (run : Select w d v elapsed) (ok : w.Valid) :
    v.Valid ∧ v.source=w.source ∧ v.loc=w.loc ∧ (∀csp,v.phi csp≤w.phi csp) ∧ elapsed≤17 := by
  cases run with
  | same => exact ⟨ok,rfl,rfl,fun _ => le_rfl,by decide⟩
  | swap turn =>
    obtain ⟨valid,heap,_,_,loc,phi,time⟩ := turn.correct ok
    exact ⟨valid,heap,loc,phi,by omega⟩

theorem Active.Valid.select (ok : w.Valid) (d : Bool) :
    ∃X v elapsed,Select w d (X:=X) v elapsed := by
  by_cases same : d=w.side
  · subst d;exact ⟨_,_,_,.same⟩
  have other : d=(!w.side) := by revert same; generalize w.side=b; cases d <;> cases b <;> decide
  subst d
  obtain ⟨z,n,run⟩ := Model.Valid.turn ok
  exact ⟨_,z,_,.swap run⟩

theorem Model.Valid.in_range (ok : v.Valid) (inside : Startup.Inside I d p L) :
    v.InRange p L := by
  have src := ok.fixedSet
  subst X
  intro gone
  obtain ⟨lo,hi,cut,e,f,low,high⟩ := inside gone
  obtain ⟨l,r,_,_,first,last,h,front,_⟩ := ok.ready.boundaries
  refine ⟨lo,hi,cut,?_⟩
  rw [first,last] at front ⊢
  exact ⟨(front (Seeding.install e h.front)).1.trans low,high.trans (front (Seeding.install f h.front)).2⟩

end Direct

end DCH.Merger.Physical.PaperReplace

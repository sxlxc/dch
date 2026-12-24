module

public import DCH.Merger.Machine.ReplaceSymbolicGather

import Mathlib.Tactic

/-! Only encoded inputs and the underlying execution relation enter the transitions. A successor specializes from its predecessor at the very same parameter. Its heap, time and output come from this run. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

variable {scale : Scale} {w : State scale} {s : Setting} {out : CallResult (State scale)}
  {loc : LocatorTable} {R : Relation}
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter scale))

def Build (I : Inputs) : Relation := fun s raw =>
  I.points⊆s.domain ∧ (Specialized.ops s).create I.left I.right raw

def Edit (w : State scale) (d : Bool) (id : ℕ) (L : List Point) : Relation := fun s raw =>
  L.toFinset⊆s.domain ∧ ∃m : s∈w.support,(Specialized.ops s).replace (w.view s m) d id L raw

def ops (scale : Scale) : Operations (State scale) where
  create a b := Runs (Build ⟨a,b⟩)
  replace w d id L := Runs (Edit w d id L)
  read w := w.read
  space w := w.volume

structure Rep (w : State scale) (I : Inputs) (loc : LocatorTable) : Prop where
  legal : I.Legal
  table : loc.deref=w.read
  members : ∀s,∀m : s∈w.support,I.points⊆s.domain ∧ Specialized.rep s (w.view s m) I loc.locate

def table (w : State scale) (name : Point → ℕ) : LocatorTable := ⟨name,w.read⟩

theorem Rep.locators (ok : Rep w I loc) :
    loc.Valid I ∧ (∀p∈I.visible,(ops scale).read w (loc.locate p)=some p) := by
  obtain ⟨sub,ready⟩ := ok.members _ w.selected
  have seen (p : Point) (m : p∈I.visible) : w.read (loc.locate p)=some p :=
    (Specialized.read sub ready m).1
  exact ⟨fun p m => by rw [ok.table];exact seen p m,seen⟩

theorem Rep.live (ok : Rep w I loc) :
    (ops scale).space w≤Specialized.rate*(1+I.left.length+I.right.length) := by
  obtain ⟨_,ready⟩ := ok.members _ w.selected
  exact (w.uniform _ w.selected).2.1.ge.trans (Specialized.live ready)

theorem fits (prior : I.points⊆s.domain) (fresh : L.toFinset⊆s.domain) :
    (I.replace d p L).points⊆s.domain := by
  intro q m
  obtain ⟨g,h⟩ := Tie.side_cases m
  by_cases eq : g=d
  · subst g
    rw [Solo.side_after] at h
    exact (splice_mem_source _ _ _ h).elim (fun was => prior (Tie.side_in was))
      (fun add => fresh (List.mem_toFinset.mpr add))
  have other : g=(!d) := by revert eq;cases d <;> cases g <;> decide
  rw [other,Solo.other_after] at h
  exact prior (Tie.side_in h)

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ScanPivotDynamicBirthBooks
import Mathlib.Tactic

/-! Refine the finite interpretations of the given execution so that the extra time and the stored reserve are uniform. Each retained view keeps its actual two descriptor books. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic Filter
open Specialized (Setting)
variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k t : ℕ} {ans : CallResult (Concrete s)} {loc : LocatorTable}
  {r : CallResult (State Online.scale)}
local notation "J" => I.replace d p L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))
local notation "before_" => 1+I.left.length+I.right.length
local notation "during_" => 1+I.left.length+I.right.length+L.length

structure ResidentState where
  base : State Online.scale
  books : ∀s∈base.support, Inventory
  saved : ℕ
  owns : ∀s,∀m : s∈base.support,Own (base.view s m).core.raw (books s m)
  same : ∀s,∀m : s∈base.support,energy (base.view s m).core.raw (books s m)=saved

theorem ResidentState.limit (w : ResidentState) : w.saved≤allocation*w.base.volume := by
  rw [←w.same _ w.base.selected,←(w.base.uniform _ w.base.selected).2.1]
  exact allowance (s:=w.base.root) (v:=w.base.view _ w.base.selected) (w.owns _ w.base.selected)

abbrev ViewPolicy := ∀s : Setting, CallResult (Concrete s) → Inventory → ℕ → Prop

def Aligned (P : ViewPolicy) (z : ResidentState) (output : List ℕ) (time peak k : ℕ) :=
  ∀s,∀m : s∈z.base.support, P s ⟨z.base.view s m,output,time,peak⟩ (z.books s m) k

theorem restrict (P : ViewPolicy) (limit : ℕ)
    (witness : ∀s,∀m : s∈r.state.support, ∃h k, P s (project r s m) h k ∧
      Own (r.state.view s m).core.raw h ∧ k≤limit) :
    ∃z k,Aligned P z r.output r.time r.peak k ∧ k≤limit ∧ z.base.volume=r.state.volume := by
  let Q := fun k s => ∃(m : s∈r.state.support) (h : Inventory),
    P s (project r s m) h k ∧ Own (r.state.view s m).core.raw h
  have costs : ∀ᶠ s in arena_,∃k≤limit,Q k s := by
    have live : ∀ᶠ s in arena_,s∈r.state.support := r.state.large
    filter_upwards [live] with s m
    obtain ⟨h,k,run,own,small⟩ := witness s m
    exact ⟨k,small,m,h,run,own⟩
  obtain ⟨k,small,live⟩ := Uniform.fixed_count limit Q costs
  let F := fun e s => ∃(m : s∈r.state.support) (h : Inventory),
    P s (project r s m) h k ∧ Own (r.state.view s m).core.raw h ∧
    energy (r.state.view s m).core.raw h=e
  have deposits : ∀ᶠ s in arena_,∃e≤allocation*r.state.volume,F e s := by
    filter_upwards [live] with s m
    obtain ⟨m,h,run,own⟩ := m
    have small := allowance (s:=s) (v:=r.state.view s m) own
    rw [(r.state.uniform s m).2.1] at small
    exact ⟨_,small,m,h,run,own,rfl⟩
  obtain ⟨e,_,many⟩ := Uniform.fixed_count _ F deposits
  obtain ⟨root,selected⟩ := many.exists
  let narrow : State Online.scale :=
    ⟨{s | F e s},many,fun s m => r.state.view s (show F e s from m).choose,root,selected,
      r.state.credit,r.state.volume,r.state.serial,
      fun s m => r.state.uniform s (show F e s from m).choose⟩
  let z : ResidentState :=
    ⟨narrow,fun s m => (show F e s from m).choose_spec.choose,e,
      fun s m => (show F e s from m).choose_spec.choose_spec.2.1,
      fun s m => (show F e s from m).choose_spec.choose_spec.2.2⟩
  exact ⟨z,k,fun s m => (show F e s from m).choose_spec.choose_spec.1,small,rfl⟩

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction

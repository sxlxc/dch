module

public import DCH.Merger.Machine.ScanPivotDynamicFleet
import Mathlib.Tactic

/-! Expose the books as part of the merger state. In every projection the inner output and time agree with the same physical run, and the old books remain available through that run. -/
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
variable {w z : ResidentState} {out : CallResult ResidentState} {peak_ time added : ℕ}
local notation "newNames_" => Tie.Book.extend (State.serial w.base) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))
local notation "first_" => Tie.Book.first I

def Initial (I : Inputs) : ViewPolicy := fun s ans h k =>
  Symbolic.Build I s ans ∧ Built s I ans h k ∧ k≤buildRate*ans.state.size+ans.time

def Updated (w : ResidentState) (d : Bool) (id : ℕ) (L : List Point) (added : ℕ) :
    ViewPolicy := fun s ans h k =>
  L.toFinset⊆s.domain ∧ ∃m : s∈w.base.support,
    Tracked s (w.base.view s m) (w.books s m) d id L ans added h k

def ops : Operations ResidentState where
  create l r out := ∃time peak k,
    Aligned (Initial ⟨l,r⟩) out.state out.output time peak k ∧
    out.time=time+k ∧ out.peak=peak+25*out.state.base.volume+64*k
  replace w d id L out := ∃time peak added k,
    Aligned (Updated w d id L added) out.state out.output time peak k ∧
    out.time=time+added+k ∧ out.peak=peak+added+25*w.base.volume+64*k
  read w := w.base.read
  space w := 25*w.base.volume

def represented (w : ResidentState) (I : Inputs) (loc : LocatorTable) := Rep w.base I loc

def potential (w : ResidentState) := Uniform.potential meter w.base+w.saved

def factor (u b a v : ℕ) := u+25*u+64*(b*u+u+a*u+6*v)

def rate := factor (Uniform.rate meter) buildRate allocation bound

theorem occupied (w : ResidentState) (s : Setting) (m : s∈w.base.support) :
    (w.base.view s m).size+(live (w.base.view s m).core.raw (w.books s m)-
      (w.base.view s m).core.raw.store.size)≤ops.space w := by
  have now := (w.owns s m).ready.space.1
  have before := (volumes (s:=s) (w.base.view s m)).1
  change _≤25*w.base.volume
  rw [←(w.base.uniform s m).2.1]
  unfold live
  omega

theorem create_total (legal : I.Legal) : ∃out,ops.create I.left I.right out := by
  obtain ⟨raw,run⟩ := Symbolic.create_total Online.scale legal
  have witness (s) (m : s∈raw.state.support) :
      ∃h k,Initial I s (project raw s m) h k ∧ Own (raw.state.view s m).core.raw h ∧
        k≤buildRate*raw.state.volume+raw.time := by
    obtain ⟨h,k,built,own,cost⟩ := initial_books (s:=s) (I:=I) (run s m).2
    refine ⟨h,k,⟨run s m,built,cost⟩,own,?_⟩
    rw [←(raw.state.uniform s m).2.1]
    exact cost
  obtain ⟨z,k,all_,_,_⟩ := restrict _ _ witness
  exact ⟨⟨z,raw.output,raw.time+k,raw.peak+25*z.base.volume+64*k⟩,
    _,_,_,all_,rfl,rfl⟩

theorem replace_total (ready : represented w I loc) (edit : LegalReplace I d p L) :
    ∃out,ops.replace w d (loc.locate p) L out := by
  obtain ⟨_,raw,added,run,rfl⟩ := Uniform.replace_total meter ready edit
  let P := Updated w d (loc.locate p) L added
  have witness (s) (m : s∈raw.state.support) :
      ∃h k,P s (project raw s m) h k ∧ Own (raw.state.view s m).core.raw h ∧
        k≤w.saved+6*bound*(1+L.length) := by
    obtain ⟨sub,n,call,fee⟩ := run s m
    obtain ⟨h,k,log,own⟩ := track (w.owns s n) call fee
    have bill := log.paid
    rw [w.same s n] at bill
    exact ⟨h,k,⟨sub,n,log⟩,own,(Nat.le_add_right ..).trans bill⟩
  obtain ⟨z,k,all_,_,_⟩ := restrict _ _ witness
  exact ⟨⟨z,raw.output,raw.time+added+k,raw.peak+added+25*w.base.volume+64*k⟩,
    _,_,_,_,all_,rfl,rfl⟩

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction

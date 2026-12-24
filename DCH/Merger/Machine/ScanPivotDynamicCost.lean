module

public import DCH.Merger.Machine.ScanPivotDynamicOperations
import Mathlib.Tactic

/-! Project each complete operation back to the underlying merger and add the book account from the same execution. The peak includes all the old books and temporary allocations throughout the update. -/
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

private theorem allows (u b a v : ℕ) : 25*u≤factor u b a v := by
  unfold factor
  omega

private theorem expand (u b a v n : ℕ) :
    factor u b a v*n=u*n+25*(u*n)+64*(b*(u*n)+u*n+a*(u*n)+6*v*n) := by
  unfold factor
  ring

private theorem creation {u b a v n time k held saved vol peak : ℕ}
    (cost : time+held≤u*n) (room : peak≤u*n)
    (size : vol≤u*n) (initial : saved≤a*vol) (extra : k≤b*vol+time) :
    time+k+(held+saved)≤factor u b a v*n ∧
      peak+25*vol+64*k≤factor u b a v*n := by
  have := Nat.mul_le_mul_left b size
  have := Nat.mul_le_mul_left a size
  rw [expand]
  constructor <;> omega

private theorem update {u b a v n m t k old next saved after vol peak fresh : ℕ}
    (cost : t+next≤old+u*n) (room : peak≤u*m)
    (size : vol≤u*m) (initial : saved≤a*vol) (extra : k+after≤saved+6*v*fresh)
    (one : fresh≤n) (two : fresh≤m) :
    t+k+(next+after)≤old+saved+factor u b a v*n ∧
      peak+25*vol+64*k≤factor u b a v*m := by
  have := Nat.mul_le_mul_left a size
  have := Nat.mul_le_mul_left (6*v) one
  have := Nat.mul_le_mul_left (6*v) two
  rw [expand,expand]
  constructor <;> omega

theorem live_bound (ready : represented w I loc) :
    ops.space w≤rate*(before_) := by
  have small : w.base.volume≤Uniform.rate meter*(before_) := Uniform.live meter ready
  change 25*w.base.volume≤_
  apply (Nat.mul_le_mul_left 25 small).trans
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (allows _ _ _ _)

theorem create_correct (legal : I.Legal) (run : ops.create I.left I.right out) :
    represented out.state I (Symbolic.table out.state.base first_) ∧
      out.output=I.visible.map first_ ∧
      out.time+potential out.state≤rate*(before_) ∧ out.peak≤rate*(before_) := by
  obtain ⟨t,peak,k,exec,clock,high⟩ := run
  let raw : CallResult (State Online.scale) := ⟨out.state.base,out.output,t,peak⟩
  have base : (Uniform.ops meter).create I.left I.right raw := fun s m => (exec s m).1
  obtain ⟨rep,order,bill,scratch⟩ := Uniform.create_correct legal base
  have small : k≤buildRate*out.state.base.volume+t := by
    rw [←(out.state.base.uniform _ out.state.base.selected).2.1]
    exact (exec _ out.state.base.selected).2.2
  refine ⟨rep,order,?_⟩
  rw [clock,high]
  exact creation (v:=bound) bill scratch (Uniform.live meter rep) out.state.limit small

theorem replace_correct (ready : represented w I loc) (edit : LegalReplace I d p L)
    (run : ops.replace w d (loc.locate p) L out) :
    represented out.state (J) (Symbolic.table out.state.base newNames_) ∧
      out.output=(report_).map newNames_ ∧
      (∀q∈I.visible,q∈(J).visible → newNames_ q=loc.locate q) ∧
      out.time+potential out.state≤potential w+rate*(1+L.length+out.output.length) ∧
      out.peak≤rate*(during_) := by
  obtain ⟨t,peak,added,k,exec,clock,high⟩ := run
  let raw : CallResult (State Online.scale) := ⟨out.state.base,out.output,t,peak⟩
  have base : (Uniform.ops meter).replace w.base d (loc.locate p) L (Uniform.charge raw added) := by
    refine ⟨raw,added,?_,rfl⟩
    intro s m
    obtain ⟨sub,n,trace⟩ := exec s m
    exact ⟨sub,n,trace.run,trace.bill⟩
  obtain ⟨rep,order,stable,bill,scratch⟩ := Uniform.replace_correct ready edit base
  have small : k+out.state.saved≤w.saved+6*bound*(1+L.length) := by
    obtain ⟨_,n,trace⟩ := exec _ out.state.base.selected
    rw [←out.state.same _ out.state.base.selected,←w.same _ n]
    exact trace.paid
  have size : w.base.volume≤Uniform.rate meter*(during_) :=
    (Uniform.live meter ready).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  refine ⟨rep,order,stable,?_⟩
  rw [clock,high]
  exact update (b:=buildRate) bill scratch size w.limit small (Nat.le_add_right ..) (by omega)

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction

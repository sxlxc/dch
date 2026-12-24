module

public import DCH.Merger.Machine.ScanPivotDynamicExterior
import Mathlib.Tactic

/-! Complete two-book preservation for the actual non-contact branch. The only source mutations are those of the measured splice. Neither orientation allocates, rebuilds or scans a layout. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp : ℕ}
  {X : Finset Point} {w : Active I} {v : Model I d X}
  {ans : CallResult (Active Y)} {f g : List Descriptor} {i j t : ℕ}
local notation "J" => I.replace d p L

variable {a : Model I d (I.side (!d)).toFinset} {lo hi : Point}
  {q : QuietTrace a p L lo hi}

theorem quiet (step : a.Step (a.loc p) L reuse csp (a.finish (a.loc p) L reuse q.result))
    (ok : a.Valid) (after : q.next.Valid)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (call : q.Runs (a.loc p) reuse)
    (front : Fore a f i) (back : Rear a g j) :
    Fore q.next f i ∧ Rear q.next g j := by
  constructor
  · have mem := (Junction.stored after).1
    have src : layout q.next (!d)=layout a (!d) := by
      change (Creation.cells (!d) q.image.A q.image.B).map _=_
      rw [call.cells,show q.start.post.chain (!d)=Creation.cells (!d) a.source.A a.source.B by cases d <;> rfl]
      rfl
    unfold Fore
    rw [src] at mem ⊢
    exact fixed_slots (sites:=a.arc.main) (target:=q.edit.sites a.arc.main)
      mem (q.edit.slots a.arc.main).symm front
  · obtain ⟨_,_,edit⟩ := step.candidates ok legal gone
    have frame : AddressFrame a q.start.post.view.old q.next := by
      rw [q.start.post.old]
      exact frame_of_edit edit ok after
    unfold Rear at back ⊢
    rw [rear_rows] at back ⊢
    exact blocks frame after q.edit.valid q.edit.left q.edit.right
      (off q.edit ok.ready.geometry.front a.arc.main a.arc.rev) call.renew.searches back

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

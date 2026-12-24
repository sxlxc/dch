module

public import DCH.Merger.Machine.ScanPivotDynamicRenewed
import Mathlib.Tactic

/-! Linear temporary and resident bounds. The temporary allowance keeps the original model and both old books, the ordinary direct call's peak, and a constant amount per paid instruction even if scratch is only reclaimed on return. -/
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

variable {a b : List Descriptor} {m n work : ℕ}

def capacity (csp : ℕ) := callPeak csp + 8000 +
    64*(60000*128+scale*endowment csp+2*rate csp)

def room (ans : CallResult (Active Y)) (f g : List Descriptor) (work : ℕ) :=
  ans.peak+(f.map Ordinary.cells).sum+(g.map Ordinary.cells).sum+64*work

theorem Renewed.room_bound {ans : CallResult (Active (I.replace d p L))}
    (run : Renewed w d p L reuse csp f g i j ans a b m n work)
    (old : ReadyBooks w f g i j) : room ans f g work≤capacity csp*(1+I.left.length+I.right.length+L.length) := by
  let limit := 1+I.left.length+I.right.length+L.length
  have fund : w.phi csp≤endowment csp*(I.left.length+I.right.length) := old.valid.funds csp
  have prior : w.size≤128*(1+I.left.length+I.right.length) := old.valid.size
  have total := result_count I d p L
  have reported : ans.output.length≤(J).visible.length := by
    rw [run.post.report,List.length_map]
    exact List.length_filter_le ..
  have small := reported.trans (visible_length _)
  have used := Nat.mul_le_mul_left (rate csp) (show 1+L.length+ans.output.length≤2*limit by unfold limit;omega)
  rw [Nat.mul_left_comm] at used
  have cash := Nat.mul_le_mul_left (endowment csp)
    (show I.left.length+I.right.length≤limit by unfold limit;omega)
  have scratch := run.post.scratch
  obtain ⟨_,amount,both⟩ := old.space
  have charged := run.price
  change _≤capacity csp*limit
  rw [capacity,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 64,Nat.add_mul,
    Nat.add_mul,Nat.mul_assoc scale,Nat.mul_assoc 2]
  unfold scale room limit at *
  omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

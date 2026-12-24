module

public import DCH.Merger.Machine.ScanPivotDynamicBorderCall
public import DCH.Merger.Machine.ScanPivotDynamicEligibility
import Mathlib.Tactic

/-! Record the legal physical invocation of each priority-coded strike. The witness carries no charge of its own. The joined splitters are executed and billed on this path in a second ledger. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic
open Specialized (Setting)
open Filter
open PaperReplace.Extended (Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k : ℕ} {ans : CallResult (Concrete s)}
  {w z : Bordered.State s.inner} {h h' : Inventory} {r : CallResult (Bordered.State s.inner)}
  {xs : List (Augment.Invocation s)} {a : Augment.Invocation s}
local notation "J" => I.replace d p L

def energy {f : Rim.Frame} (w : Bordered.State f) (h : Inventory) := reserve w h + bound * concealed w.inputs

private theorem account {k old new v n m u a : ℕ}
    (cost : k+new≤old+v*(1+n+m)) (kept : u+m≤a+1+n) :
    k+(new+v*u) ≤ old+v*a+2*v*(1+n) := by
  have banked := Nat.mul_le_mul_left v kept
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one] at banked
  rw [Nat.mul_add,Nat.mul_add v 1,Nat.mul_one] at cost
  rw [Nat.mul_assoc 2,Nat.mul_add v 1,Nat.mul_one]
  omega

theorem strike {loc next : LocatorTable} (prior : Bordered.rep w I loc)
    (edit : LegalReplace I d p L) (one : Recorded w I loc h d p L r next h' k) :
    k+energy r.state h'≤energy w h+2*bound*(1+L.length) := by
  have price := one.paid
  rw [one.post.ordered,List.length_map] at price
  rw [energy,energy,prior.1,one.post.valid.1]
  exact account price (released edit)

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction

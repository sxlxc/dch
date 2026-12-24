module

public import DCH.Hull.ChartBucketRisePatchTicketSplitClock
public import DCH.IntervalTree.SplitCreditShape
import Mathlib.Tactic

/-! Price the whole publication history term from the current symbolic tree, at any depth. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise
open IntervalTree Parametric Kinetic BTree Perturb Filter
open Maintenance.SplitCredit
open Sentinels.Symbolic (endpoints Report)
open scoped Classical
variable {c : Config} {idx : Epoch} {ids : List ℕ} {ticket : Point → ℕ} {rs : List Report}

def moveRate (M j : ℕ) := Split.unit M+148+2*BucketMemory.Native.charge (j^4)
def splitFund (M j : ℕ) (idx : Epoch) := balance j idx.tree.root*moveRate M j

theorem funded (M : ℕ) (large : 256≤c.exponent) :
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c idx η ids ticket rs,
      clock M c (past p (endpoints rs))+
        splitFund M c.exponent (Stream.actual c idx ids ticket rs)≤
      clock M c p.past+splitFund M c.exponent idx+
        (endpoints rs).length*perKey c.exponent*moveRate M c.exponent := by
  filter_upwards [projected c idx ids ticket rs (endpoints rs)] with η eq
  intro p
  have after : ((Stream.inserted c idx rs).tree.root.real c.tag η).forget=
      root (degree c.exponent) (past p (endpoints rs)) := by
    change ((interim c idx (endpoints rs)).real c.tag η).endpoints.root.forget=_
    rw [eq p]
    change (stageOf p (endpoints rs)).endpoints.root.forget=_
    rw [track large]
  have before : (idx.tree.root.real c.tag η).forget=root (degree c.exponent) p.past := by
    change (idx.real c.tag η).endpoints.root.forget=_
    rw [p.old.state.state]
    change p.old.state.shadow.endpoints.root.forget=_
    rw [p.track]
  have room : ((values c η (endpoints rs)).reverse++p.past).length≤2^(c.exponent+6) := by
    rw [List.length_append,List.length_reverse,values,List.length_map,Nat.add_comm]
    exact p.room
  have price := Nat.mul_le_mul_right (moveRate M c.exponent) (paid large _ _ room)
  rw [List.length_reverse,values,List.length_map,Nat.add_mul,Nat.add_mul,Nat.add_mul] at price
  unfold splitFund
  rw [ChildEdit.Ancestor.InPlacePort.actual_root,balance_real c.tag η,balance_real c.tag η,
    after,before]
  exact price

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise

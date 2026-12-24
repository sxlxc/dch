module

public import DCH.Hull.ChartBucketWindow
public import DCH.Bootstrap
import Mathlib.Tactic

/-! End-to-end publication of a stream of resolved line edits at one
bootstrap level. The exceptional term is evaluated on the same real
failed-row list used in the forced-deletion analysis. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Batch
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open scoped Classical

local notation "comparisonCost" => IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCompare.clock

def charge (N j n f : ℕ) :=
  n*((6*Write.ordinary N+22)*logBudget j)+f*(Write.deletion*(j^4*logBudget (j^4)))+6

private theorem regular (N j : ℕ) :
    Write.ordinary N*logBudget (j^4)+22 ≤ (6*Write.ordinary N+22)*logBudget j := by
  have pos : 1≤logBudget j := Nat.le_add_right 1 _
  have small := logBudget_power j 4
  have factor := Nat.mul_le_mul_left (Write.ordinary N) (show logBudget (j^4)≤6*logBudget j by omega)
  have slack := Nat.mul_le_mul_left 22 pos
  rw [Nat.add_mul,Nat.mul_assoc,mul_left_comm]
  linarith only [factor,slack]

theorem paid {N c epoch xs q fb s t m b e k} (done : Done N c q fb epoch xs s t m b e k 6) :
    k+c.potential b (result c epoch xs) ≤ c.potential m epoch+
      charge N c.exponent xs.length (failures c epoch xs).length := by
  have per := Nat.mul_le_mul_left xs.length (regular N c.exponent)
  have bill := done.paid
  unfold price at bill
  unfold charge
  omega

/-- Input cells supply the previously resolved chunk locations. The
controller itself reads every cell, selects the actual owner, updates
the three lists, repairs the old resident, and publishes the chunk.
The final archive and query directory are on the returned heap. -/
theorem publication_runs {c : Config} {epoch : Epoch} {xs : Edits} {q : Rows 6} {fb : Row} {m : Fleet}
    (s : Mem) (old : Archive c s.heap m epoch q fb) (inj : Injective c)
    (packet : Cells c q fb (s.reg (upper 0)) xs) (large : 256≤c.exponent)
    (spec : Publication c epoch xs) :
    ∃t b e k,program.Runs s t k (peak c s m xs) ∧
      Done comparisonCost c q fb epoch xs s t m b e k 6 ∧
      Layer mutableBase c.exponent (result c epoch xs) c.tag (Arena.project t.heap) c.root ∧
      ∀ᶠ η in PositiveLimit,∀w : Window c epoch xs η,
        k+c.potential b (result c epoch xs) ≤ c.potential m epoch+
          charge comparisonCost c.exponent xs.length w.failed.length := by
  obtain ⟨t,b,e,k,go,done⟩ := program_runs inj xs old packet (spec.safe large)
  refine ⟨t,b,e,k,go,done,done.archive.index.layer,?_⟩
  filter_upwards [shadow_failures c epoch xs] with η agree
  intro w
  rw [←agree w]
  exact paid done

end DCH.Primal.Physical.ChartIndex.Buckets.Batch

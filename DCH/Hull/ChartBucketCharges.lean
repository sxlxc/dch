module

public import DCH.Hull.ChartBucketCost
public import DCH.Hull.ChartBucketQueue
import Mathlib.Tactic

/-! Count forced deletions at the intermediate state where each activity
interval was actually tested. Specialization gives exactly the real
failure list used by the publication analysis. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Batch
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open IntervalTree.Sentinels.Symbolic (writeAll powers editReal write_real Mutable)
open scoped Classical

def result (c : Config) (epoch : Epoch) (xs : Edits) : Epoch :=
  (writeAll baseHeap.toVerticalHeap c.point (powers c.tag) epoch xs).ret.data

def Safe (c : Config) : Epoch → Edits → Prop
  | _,[] => True
  | epoch,(i,d)::xs =>
    let next := Write.result c epoch i d
    Bounded c next ∧ Safe c next xs

def failures (c : Config) : Epoch → Edits → List ℕ
  | _,[] => []
  | epoch,(i,d)::xs =>
    let tail := failures c (Write.result c epoch i d) xs
    if Write.forced c epoch i d then i::tail else tail

def price (N : ℕ) (c : Config) (epoch : Epoch) (xs : Edits) :=
  xs.length*(Write.ordinary N*logBudget (c.exponent^4)+22)+
  (failures c epoch xs).length*(Write.deletion*(c.exponent^4*logBudget (c.exponent^4)))

theorem price_cons (N : ℕ) (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) (xs : Edits) :
    price N c epoch ((i,d)::xs)=
      Write.budget N c.exponent (Write.forced c epoch i d)+22+price N c (Write.result c epoch i d) xs := by
  simp only [price,Write.budget,List.length_cons,failures]
  split <;> simp only [List.length_cons,Nat.add_one_mul] <;> omega

theorem failures_real (c : Config) (epoch : Epoch) (xs : Edits) :
    ∀ᶠ η in PositiveLimit, failures c epoch xs=
      Maintenance.failedRows baseHeap.toVerticalHeap c.point (epoch.real c.tag η)
        (xs.map (editReal c.tag η)) := by
  induction xs generalizing epoch with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons e xs ih =>
    obtain ⟨i,d⟩ := e
    filter_upwards [Write.forced_real c epoch i d,(write_real baseHeap.toVerticalHeap c.point c.tag epoch i d).2,
      ih (Write.result c epoch i d)] with η test eq rest
    have step : (Maintenance.write baseHeap.toVerticalHeap c.point (epoch.real c.tag η) i
        (d.map (IntervalTree.Sentinels.Symbolic.Target.real c.tag η))).ret=
        (Write.result c epoch i d).real c.tag η := by
      rw [eq];rfl
    change Write.forced c epoch i d=true ↔
      BucketMemory.forced (epoch.real c.tag η).extents ((epoch.real c.tag η).db.links.actual.owner i)
        ((d.map (IntervalTree.Sentinels.Symbolic.Target.real c.tag η)).map Maintenance.Target.placement) at test
    simp only [List.map_cons,editReal,Maintenance.failedRows,failures,step,test,rest]

theorem safe_of_prefixes (c : Config) (epoch : Epoch) (xs : Edits)
    (bounds : ∀ys zs,xs=ys++zs → ys≠[] → Bounded c (result c epoch ys)) :
    Safe c epoch xs := by
  induction xs generalizing epoch with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    refine ⟨bounds [(i,d)] xs rfl (by simp),ih (Write.result c epoch i d) ?_⟩
    intro ys zs eq _
    exact bounds ((i,d)::ys) zs (by rw [eq];rfl) (by simp)

end DCH.Primal.Physical.ChartIndex.Buckets.Batch

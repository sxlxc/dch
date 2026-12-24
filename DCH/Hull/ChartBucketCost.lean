module

public import DCH.Hull.ChartBucketEditor
public import DCH.IntervalTree.SymbolicTransaction
public import DCH.IntervalTree.ForcedReport
import Mathlib.Tactic

/-! Bound the physical editor's price by a logarithmic charge per line
and the base deletion price exactly on the failures counted by the
paper's barrier argument. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Write
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open IntervalTree.Sentinels.Symbolic.RecordKeys
open Incremental.ResidentBase (deleteRate)
open scoped Classical

def failure : Change → Bool
  | .transfer _ _ => true
  | _ => false

def forced (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :=
  failure (effect c epoch i (packet c d))

def ordinary (N : ℕ) := 2*N+3*(Incremental.TrackedChain.rate+11)+deleteRate+1550
def deletion := deleteRate+3
def budget (N j : ℕ) (failed : Bool) :=
  ordinary N*logBudget (j^4) + if failed then deletion*(j^4*logBudget (j^4)) else 0

private theorem price_bound (x y N n a b : ℕ) (hx : x≤n) (hy : y≤n) :
    2*N+321+((b*(1+x)*logBudget x+(3*x+20)+198)+(a*logBudget y+183)+11)+
        2*(a*logBudget n+208+196) ≤
      (2*N+3*a+b+1550)*logBudget n+(b+3)*(n*logBudget n) := by
  have l := Rebuild.logBudget_mono hx
  have r := Rebuild.logBudget_mono hy
  have pos : 1≤logBudget n := Nat.le_add_right 1 _
  have first := Nat.mul_le_mul (Nat.mul_le_mul_left b (Nat.add_le_add_left hx 1)) l
  have second := Nat.mul_le_mul_left a r
  have fixed := Nat.mul_le_mul_left (2*N+1550) pos
  have scan := Nat.mul_le_mul hx pos
  linarith only [first,second,fixed,scan]

private theorem usual_bound (y N n a b : ℕ) (hy : y≤n) :
    2*N+321+(a*logBudget y+183)+2*(a*logBudget n+208+196) ≤ (2*N+3*a+b+1550)*logBudget n := by
  have pos : 1≤logBudget n := Nat.le_add_right 1 _
  have second := Nat.mul_le_mul_left a (Rebuild.logBudget_mono hy)
  have fixed := Nat.mul_le_mul_left (2*N+1550) pos
  linarith only [second,fixed,Nat.zero_le (b*logBudget n)]

private theorem base_bound (N : ℕ) (c : Config) :
    2*N+321+0+c.price ≤ ordinary N*logBudget (c.exponent^4)+0 := by
  have paid := usual_bound _ N _ (Incremental.TrackedChain.rate+11) deleteRate (le_refl (c.exponent^4))
  rw [Nat.add_zero]
  exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _).trans (paid.trans_eq (Nat.add_zero _).symm)

variable {c : Config} {h : Rows 6} {m : Fleet} {epoch : Epoch}

theorem price_le (old : At c h m epoch) (N i : ℕ) (d : Request)
    (room : Registry.Native.Room c.registry (dest d)) :
    price N c epoch i d ≤ budget N c.exponent (forced c epoch i d) := by
  unfold price forced
  cases d with
  | none => exact base_bound N c
  | some v =>
    have active : c.active v.placement.node := room _ rfl
    have cap := old.count_le active
    simp only [packet,Option.map_some,effect]
    cases own : epoch.db.links.actual.owner i with
    | none =>
      exact (usual_bound _ N _ (Incremental.TrackedChain.rate+11) deleteRate cap).trans_eq (Nat.add_zero _).symm
    | some u =>
      simp only [decideChange]
      cases fits c epoch u (Placement.named c.tag v.placement) with
      | true => exact base_bound N c
      | false =>
        have first := old.count_le (old.joint.registry.room .actual i u own)
        have valid := (BucketMemory.erase_ok _ _ _ old.valid old.distinct i).1.2.1 v.placement.node
        have second : count (removed c epoch i) v.placement.node≤c.exponent^4 :=
          valid.2.1.le.trans (((removed c epoch i).db.heaps v.placement.node).epoch.subset.trans
            ((removed_history c epoch i v.placement.node).trans (old.bound _ active)))
        exact price_bound _ _ N _ (Incremental.TrackedChain.rate+11) deleteRate first second

theorem forced_real (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :
    ∀ᶠ η in PositiveLimit, forced c epoch i d=true ↔
      BucketMemory.forced (epoch.tree.table c.tag η) (epoch.db.links.actual.owner i)
        ((d.map (IntervalTree.Sentinels.Symbolic.Target.real c.tag η)).map Maintenance.Target.placement) := by
  cases d with
  | none =>
    exact Eventually.of_forall fun _ => by
      simp [forced,packet,effect,failure,BucketMemory.forced]
  | some v =>
    cases own : epoch.db.links.actual.owner i with
    | none =>
      exact Eventually.of_forall fun _ => by
        simp [forced,packet,effect,own,decideChange,failure,BucketMemory.forced]
    | some u =>
      have test := (IntervalTree.Sentinels.Symbolic.Site.fits_real c.tag
        (epoch.tree.extents u) v.placement.lo v.placement.hi).2
      filter_upwards [test] with η eq
      have iff_ : fits c epoch u (Placement.named c.tag v.placement)=true ↔
          Sentinels.fits (epoch.tree.table c.tag η u) (v.placement.lo.raw c.tag η) (v.placement.hi.raw c.tag η) := by
        simp only [fits,Placement.named,Site.fits_named,eq,decide_eq_true_eq]
        rfl
      simp only [forced,packet,effect,Option.map_some,own,decideChange,iff_]
      simp [BucketMemory.forced,IntervalTree.Sentinels.Symbolic.Target.real,IntervalTree.Sentinels.Symbolic.Placement.real]
      split <;> simp_all [failure]

end DCH.Primal.Physical.ChartIndex.Buckets.Write

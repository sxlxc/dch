module

public import DCH.Hull.ChartBucketCarryTrail
import Mathlib.Tactic

/-! Charge every structural carry to the collect traversal in the
corresponding symbolic repair. Each higher level pays only for the
difference between its own time and its selected child's time. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

def cost (c : Config) (x : Leaf) (base j k) (z : Tier k) := (grow c x base j k z).time

variable {journal : Rows 6} {c : Config} {fb : Row} {x : Leaf} {base a k j d height : ℕ}
    {w tail : Word} {q : Rows 6} {t : Tier height}

theorem delta (c : Config) (x : Leaf) (base j k) (z : Tier (k+1)) :
    cost c x base z.1 k (child c x k z)+
      (fixPage c x k z (growth c x base z.1 k (child c x k z))).time≤cost c x base j (k+1) z := by
  unfold cost
  conv => rhs;unfold grow;rw [Sentinels.Symbolic.growWrites]
  let search := z.2.dir.seek (Sentinels.Symbolic.powers c.tag) (.key x.atom) []
  change _≤search.time+(grow c x base z.1 k (child c x k z)).time+
    (fixPage c x k z (growth c x base z.1 k (child c x k z))).time+21
  omega

theorem Trail.le {z : Tier k} (path : Trail c fb journal x base a k z j d w q height t) :
    cost c x base j k z≤cost c x base base height t := by
  induction path with
  | root => exact le_rfl
  | up _ _ _ _ _ ih => exact le_trans (le_trans (Nat.le_add_right ..) (delta _ _ _ _ _ _)) ih

theorem extent (st : Block) (g) (f : Focus) (l h : Element) :
    (NavigationOverflow.sequence f l h).length≤(st.repair g f (.two l h)).time := by
  have cost := collect_le (Page.close f.path (Page.link (.tip l) (.tip h))).ret []
  simp only [NavigationRepairFocus.close_items,Page.link,PageCollectMachine.items,List.length_append,
    List.length_cons,List.length_nil] at cost
  simp only [NavigationOverflow.sequence,List.length_append,List.length_cons,Sentinels.Symbolic.RecordKeys.Store.repair,Page.link]
  split <;> dsimp only <;> omega

theorem Level.charge {z : Tier (k+1)} {result} (old : Level c fb x base q journal w tail d result k z)
    {l b : Tier k} (pair : (growth c x base z.1 k (child c x k z)).result=.two l b) (j) :
    cost c x base z.1 k (child c x k z)+z.2.arity+1≤cost c x base j (k+1) z := by
  obtain ⟨a,left,at_,right,_,shelf⟩ := old.data c.page (fun _ _ => rfl)
  have count := shelf.arity
  rw [shelf.cut,List.length_append,List.length_cons] at count
  have first := shelf.before.length_eq
  have last := shelf.after.length_eq
  rw [List.length_map] at first last
  have credit := extent (namedStore c c.page k z) (degree c.exponent) (namedFocus c c.page x k z)
    (key c c.page k l) (key c c.page k b)
  rw [page_named pair] at credit
  simp only [NavigationOverflow.sequence,List.length_append,List.length_cons] at credit
  have sum := delta c x base j k z
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry

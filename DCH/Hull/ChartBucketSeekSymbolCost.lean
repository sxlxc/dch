module

public import DCH.Hull.ChartBucketSeekPrice
import Mathlib.Tactic

/-! On an unequal endpoint, the symbolic insertion traverses the
entire edited bottom store. Charge the native first repair to exactly
this traversal in the same call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open NavigationOverflow (sequence)
open NavigationRepairFocus (prior following)
open PageCollectMachine (items)
open scoped Classical

theorem collect_le {α : Type} (p : Page α) (xs) :
    (items p).length≤(p.collect xs).time := by
  induction p generalizing xs with
  | tip => exact le_rfl
  | fork lo hi a b l r il ir =>
    have one := il (r.collect xs).ret
    have two := ir xs
    simp only [Page.collect,items,List.length_append]
    omega

theorem length_le (st : NamedSide) (g : ℕ) (f : Page.Focus PairPage.Named) (l h p q : Entry) :
    (sequence f l h).length≤(st.repair g f (.two p q)).time := by
  have cost := collect_le (Page.close f.path (Page.link (.tip p) (.tip q))).ret []
  simp only [NavigationRepairFocus.close_items,Page.link,items,List.length_append,
    List.length_cons,List.length_nil] at cost
  simp only [NavigationOverflow.sequence,List.length_append,List.length_cons,Sentinels.Symbolic.RecordKeys.Store.repair,Page.link]
  split <;> dsimp only <;> omega

theorem local_le (st : NamedSide) (g parent fresh : ℕ) (z : PairPage.Named) (x : Key)
    (f : Page.Focus PairPage.Named) (l h : Entry)
    (miss : (test (.key x) (.key z.2)).ret≠.eq) :
    let i := (growWrites g x parent fresh 0 z).ret.batch
    (sequence f l h).length≤(st.repair g f (i.result.map (entry 0))).time := by
  cases e : (test (.key x) (.key z.2)).ret with
  | eq => exact (miss e).elim
  | lt | gt => simp only [growWrites,e,initial,BTree.Growth.map];apply length_le

variable {c : Config} {epoch : Epoch} {x : Leaf} {k : ℕ} {t : Sentinels.Symbolic.Tree (k+1)}

theorem bottom_le (o : Ordering) (parent fresh g : ℕ)
    (miss : order c x (k+1) t≠.eq) :
    (entries c epoch x (bottom c x k t) o).length≤
      (Sentinels.Symbolic.growWrites (powers c.tag) g x parent fresh (k+1) t).time := by
  induction k generalizing parent with
  | zero =>
    let st := store c t
    let query := Key.named c.tag x
    let f := (st.dir.seek query []).ret.1
    have decision : (test (.key query) (.key f.entry.data.2)).ret≠.eq := miss
    have low := local_le st g t.1 fresh f.entry.data query f (lo c epoch x t o) (hi c epoch x t o) decision
    have named := Page.seek_named c.tag (treeNamed c.tag 0) x t.2.dir []
    simp only [List.map_nil] at named
    have eq : f=focusAt c t x := congrArg (fun p => p.ret.1) named
    change (sequence (focusAt c t x) _ _).length≤_
    rw [←eq]
    have same := congrArg (fun p => p.time) (grow_named c.tag g x parent fresh 1 t)
    apply Nat.le_trans low
    apply Nat.le_trans _ (le_of_eq same)
    change _≤(growWrites g query parent fresh 1 (t.1,st)).time
    rw [growWrites]
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
  | succ k ih =>
    rw [order_node] at miss
    have sub := ih t.1 miss
    rw [bottom,Sentinels.Symbolic.growWrites]
    exact sub.trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)) (Nat.le_add_right ..))

theorem entries_le (root : epoch.tree.root=.live (k+1) t) (miss : order c x (k+1) t≠.eq) (o : Ordering) :
    (entries c epoch x (bottom c x k t) o).length≤keyTime c epoch x := by
  apply Nat.le_trans (bottom_le (epoch:=epoch) o epoch.tree.fresh (epoch.tree.fresh+1) (degree c.exponent) miss)
  unfold keyTime
  simp only [Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root]
  split <;> omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up

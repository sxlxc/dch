module

public import DCH.Hull.ChartBucketSeekAssemble
import Mathlib.Tactic

/-! Identify the symbolic growth result of the bottom store, including
the separator fields and the allocator-selected logical sibling. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open IntervalTree Parametric Kinetic Perturb Filter
open Sentinels.Symbolic
open BTree (Growth)
open scoped Classical

variable {c : Config} {epoch : Epoch} {k : ℕ} {z : Parent} {x : Leaf} {o : Ordering}

theorem focus_item (c : Config) (x : Leaf) {ok : Sentinels.Symbolic.Tree k→Prop}
    {p : Page (Sentinels.Symbolic.Tree k)} (v : Well k ok p) (fs : List (Page.Frame (Sentinels.Symbolic.Tree k))) :
    let e := (p.seek (powers c.tag) (.key x.atom) fs).ret.1.entry
    e∈p.items ∧ e=entry k e.data := by
  induction v generalizing fs with
  | tip =>
    simp only [Page.seek,Page.items]
    cases k <;> exact ⟨List.mem_cons_self,rfl⟩
  | @link l r _ _ il ir =>
    simp only [Page.link,Page.seek,Page.items]
    split
    · obtain ⟨mem,eq⟩ := il (.left r::fs)
      exact ⟨List.mem_append_left _ mem,eq⟩
    · obtain ⟨mem,eq⟩ := ir (.right l::fs)
      exact ⟨List.mem_append_right _ mem,eq⟩

theorem bottom_valid (x : Leaf) {e : ℕ→Site} {t : Sentinels.Symbolic.Tree (k+1)} (v : Cached e (k+1) t) :
    (bottom c x k t).1∈nodes (k+1) t ∧ Cached e 1 (bottom c x k t) := by
  induction k with
  | zero => exact ⟨List.mem_cons_self,v⟩
  | succ k ih =>
    rw [Cached] at v
    have next := (retrace (powers c.tag) x v.2 []).1
    obtain ⟨mem,cached⟩ := ih next
    exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,(focus_item c x v.2 []).1,mem⟩),cached⟩

theorem older_node (logical : Packet.Current c epoch) (j : ℕ) (hit : j∈epoch.tree.root.nodes) :
    j<epoch.tree.fresh := by
  obtain ⟨η,⟨p⟩⟩ := logical.exists
  have keys : epoch.tree.real c.tag η=p.state.shadow.endpoints := congrArg (fun z => z.endpoints) p.state.state
  have valid := p.state.sound.tree.2.2
  rw [←keys] at valid
  apply valid
  rw [←Root.nodes_real c.tag η] at hit
  exact hit

def one (epoch : Epoch) (c : Config) (x : Leaf) (z : Parent) (o : Ordering) : PairPage.Child :=
  if o=.lt then (epoch.tree.fresh+1,x) else (site c x z).entry.data
def two (epoch : Epoch) (c : Config) (x : Leaf) (z : Parent) (o : Ordering) : PairPage.Child :=
  if o=.lt then (site c x z).entry.data else (epoch.tree.fresh+1,x)
def fixed (c : Config) (epoch : Epoch) (x : Leaf) (z : Parent) (o : Ordering) :=
  (z.2.repair (degree c.exponent) (site c x z)
    (.two (entry 0 (one epoch c x z o)) (entry 0 (two epoch c x z o)))).ret
def changed (c : Config) (epoch : Epoch) (x : Leaf) (z : Parent) (o : Ordering) :=
  ((store c z).repair (degree c.exponent) (focusAt c z x)
    (.two (lo c epoch x z o) (hi c epoch x z o))).ret
def event (epoch : Epoch) (z : Parent) (parent : ℕ) (l r : Sentinels.Symbolic.Store PairPage.Child) :
    Sentinels.Symbolic.Event :=
  ⟨z.1,epoch.tree.fresh+2,parent,l.dir.high,r.dir.low,1⟩

theorem named (cached : Cached epoch.tree.extents 1 z) (x : Leaf) (o : Ordering) :
    changed c epoch x z o=(fixed c epoch x z o).map
      (RecordKeys.Store.named c.tag (RecordKeys.treeNamed c.tag 0)) := by
  rw [Cached] at cached
  have eq : (site c x z).entry=entry 0 (site c x z).entry.data := (focus_item c x cached.2 []).2
  have focus_ : (focusAt c z x).entry=PairPage.item c (site c x z).entry.data := by
    change RecordKeys.Item.named c.tag (RecordKeys.treeNamed c.tag 0) (site c x z).entry=_
    exact congrArg (RecordKeys.Item.named c.tag (RecordKeys.treeNamed c.tag 0)) eq
  have repair := RecordKeys.Store.repair_named c.tag (RecordKeys.treeNamed c.tag 0) (degree c.exponent)
    z.2 (site c x z) (.two (entry 0 (one epoch c x z o)) (entry 0 (two epoch c x z o)))
  have ret := congrArg (fun y => y.ret) repair
  unfold changed lo hi
  rw [focus_]
  by_cases lt : o=.lt
  · simp only [left,right,fixed,one,two,lt,↓reduceIte]
    simp only [one,two,lt,↓reduceIte,Growth.map] at ret
    exact ret
  · simp only [left,right,fixed,one,two,lt,↓reduceIte]
    simp only [one,two,lt,↓reduceIte,Growth.map] at ret
    exact ret

theorem local_batch (parent : ℕ) (dec : order c x 1 z=o) (miss : o≠.eq) :
    (growWrites (powers c.tag) (degree c.exponent) x parent (epoch.tree.fresh+1) 1 z).ret.batch=
      attach z.1 parent ⟨.two (one epoch c x z o) (two epoch c x z o),[],epoch.tree.fresh+2⟩
        (fixed c epoch x z o) := by
  rw [order_node,order_leaf] at dec
  cases o with
  | eq => contradiction
  | lt | gt => simp only [growWrites,dec,initial];rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up

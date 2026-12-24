module

public import DCH.Hull.ChartBucketSeekCompare
import Mathlib.Tactic

/-! An equal endpoint leaves all actual nodes unchanged. The symbolic
counter still reserves a possible new root. Explicit canonical cache
equalities suffice even when several names denote the same cut. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open IntervalTree Parametric
open Sentinels.Symbolic
open RecordKeys (treeNamed Key test test_kk)
open RecordKeys.HierarchySeekMachine (descent)
open scoped Classical

inductive Well (k : ℕ) (ok : Sentinels.Symbolic.Tree k → Prop) : Page (Sentinels.Symbolic.Tree k) → Prop
  | tip {t} (valid : ok t) : Well k ok (.tip (entry k t))
  | link {l r} (a : Well k ok l) (b : Well k ok r) : Well k ok (.link l r)

def Cached (e : ℕ → Site) : (k : ℕ) → Sentinels.Symbolic.Tree k → Prop
  | 0,t => e (self 0 t).addr=self 0 t
  | k+1,t => e (self (k+1) t).addr=self (k+1) t ∧ Well k (Cached e k) t.2.dir

variable {c : Config} {k : ℕ} {e : ℕ → Site} {t : Sentinels.Symbolic.Tree k} {x : Leaf}

theorem retrace (exp : Point → ℕ) (x : Leaf) {p : Page (Sentinels.Symbolic.Tree k)} {ok : Sentinels.Symbolic.Tree k → Prop}
    (valid : Well k ok p) (fs : List (Page.Frame (Sentinels.Symbolic.Tree k))) :
    let hit := (p.seek exp (.key x.atom) fs).ret.1
    ok hit.entry.data ∧ (Page.close hit.path (.tip (entry k hit.entry.data))).ret=(Page.close fs p).ret := by
  induction valid generalizing fs with
  | tip good =>
    simp only [Page.seek]
    cases k <;> exact ⟨good,rfl⟩
  | @link l r _ _ il ir =>
    simp only [Page.link,Page.seek]
    split
    · exact il (.left r::fs)
    · exact ir (.right l::fs)

theorem order_leaf (c : Config) (x : Leaf) (t : Sentinels.Symbolic.Tree 0) :
    order c x 0 t=(Sentinels.Symbolic.compare (powers c.tag) (.key x.atom) (.key t.2.atom)).ret := by
  simp only [order,tree,descent,treeNamed,test_kk]

theorem descent_leaf (a : Key) (k) (t : RecordKeys.Tree k) (fs gs) :
    (descent a k t fs).1=(descent a k t gs).1 := by
  induction k generalizing fs gs with
  | zero => rfl
  | succ k ih => simp only [descent];apply ih

theorem order_node (c : Config) (x : Leaf) (t : Sentinels.Symbolic.Tree (k+1)) :
    order c x (k+1) t=order c x k (t.2.dir.seek (powers c.tag) (.key x.atom) []).ret.1.entry.data := by
  have named := RecordKeys.Page.seek_named c.tag (treeNamed c.tag k) x t.2.dir []
  simp only [List.map_nil] at named
  simp only [order,tree,treeNamed,descent,RecordKeys.Store.named,named,
    RecordKeys.Page.Focus.named,RecordKeys.Item.named]
  rw [descent_leaf _ _ _ (_::_) []]

theorem hit_log (valid : Cached e k t) (equal : order c x k t=.eq) (g parent fresh : ℕ) :
    let log := (growWrites (powers c.tag) g x parent fresh k t).ret
    log.batch=⟨.one t,[],fresh⟩ ∧ Sentinels.Symbolic.publish e log.writes=e := by
  induction k generalizing parent with
  | zero =>
    rw [order_leaf] at equal
    rw [Cached] at valid
    simp only [growWrites,equal,initial,writeRoots,Sentinels.Symbolic.publish]
    exact ⟨trivial,Function.update_eq_self_iff.mpr valid.symm⟩
  | succ k ih =>
    rw [order_node] at equal
    rw [Cached] at valid
    obtain ⟨sub,back⟩ := retrace (powers c.tag) x valid.2 []
    obtain ⟨batch,writes⟩ := ih sub equal t.1
    simp only [Page.close] at back
    simp only [growWrites,batch,BTree.Growth.map,Sentinels.Symbolic.Store.repair,back,attach,writeRoots,Sentinels.Symbolic.publish,writes]
    exact ⟨trivial,Function.update_eq_self_iff.mpr valid.1.symm⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek

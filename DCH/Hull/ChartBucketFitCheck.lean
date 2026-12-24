module

public import DCH.Hull.ChartBucketFitCanonical
public import DCH.Hull.ChartBucketFitNext
import Mathlib.Tactic

/-! The first pair and each in-capacity edit establish all cache and
freshness facts needed for the following call. Equal endpoints consume
a reserved address but leave the stored tree unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

open Sentinels.Symbolic (powers)
variable {nextZ : Parent} {a' : Layout} {w' : Word} {ticket : Point→ℕ}
    {rep : Sentinels.Symbolic.Report} {ids : List ℕ}

def ChildOK (epoch : Epoch) (r : ℕ) (y : Child) :=
  Cached epoch.tree.extents 0 y ∧ y.1≠r ∧ y.1≤epoch.tree.fresh

structure Checked (c : Config) (epoch : Epoch) (z : Parent) : Prop where
  extent : epoch.tree.extents z.1=Sentinels.Symbolic.self 1 z
  members : Well 0 (ChildOK epoch z.1) z.2.dir
  limit : ∀i,c.active i → i<epoch.tree.fresh

theorem Checked.cached (v : Checked c epoch z) : Cached epoch.tree.extents 1 z := by
  rw [Cached]
  exact ⟨v.extent,v.members.weaken (fun _ h => h.1)⟩

theorem Checked.unused (v : Checked c epoch z) : ¬c.active (epoch.tree.fresh+1) :=
  fun h => Nat.not_succ_le_self _ (v.limit _ h).le

theorem Checked.extra (v : Checked c epoch z) (tree : out.tree=epoch.tree) (e' : Extras) :
    Checked (atExtra c e') out z := by
  have same : ChildOK out z.1=ChildOK epoch z.1 := by unfold ChildOK;rw [tree]
  exact ⟨by rw [tree];exact v.extent,by rw [same];exact v.members,by rw [tree];exact v.limit⟩

theorem first_checked {rs} (empty : epoch.tree.root=.empty)
    (ok : Stream.Legal c epoch ids ticket (rep::rs))
    (live : ∀j,c.active j → j<epoch.tree.fresh+3) :
    Checked c (Stream.inserted c epoch [rep]) (initialRoot epoch rep) := by
  rw [First.head_eq empty ok]
  refine ⟨Function.update_self ..,Well.link
    (.tip (t:=First.low epoch rep) ⟨?_,?_,?_⟩) (.tip (t:=First.high epoch rep) ⟨?_,?_,?_⟩),
    fun _ hj => live _ hj⟩
  · change Cached (First.target epoch rep).extents 0 (First.low epoch rep)
    simp [Cached,First.target,First.parent,First.low,First.staged,First.start,First.reserve,LeafPage.leaf,
      LeafPage.tree,Sentinels.Symbolic.self,Function.update_of_ne]
    rw [Function.update_of_ne (show epoch.tree.fresh≠epoch.tree.fresh+1+1 by omega),Function.update_self]
  · change epoch.tree.fresh≠epoch.tree.fresh+1;omega
  · change epoch.tree.fresh≤epoch.tree.fresh+3;omega
  · change Cached (First.target epoch rep).extents 0 (First.high epoch rep)
    simp [Cached,First.target,First.parent,First.high,First.staged,First.start,First.reserve,LeafPage.leaf,
      LeafPage.tree,Sentinels.Symbolic.self,Function.update_of_ne]
  · change epoch.tree.fresh+2≠epoch.tree.fresh+1;omega
  · change epoch.tree.fresh+2≤epoch.tree.fresh+3;omega

theorem bumped (v : Checked c epoch z) (active : c.active z.1)
    (room : z.2.arity<2*degree c.exponent) (fit_ : fixed c epoch x z o=.one l)
    (fresh : ∀i,post.active i → c.active i ∨ i=epoch.tree.fresh+1) :
    Checked post (stamped (terminal epoch x) (z.1,l)) (z.1,l) := by
  let after := stamped (terminal epoch x) (z.1,l)
  have before : Well 0 (ChildOK after z.1) z.2.dir := by
    apply v.members.weaken
    intro y hy
    obtain ⟨linked,ne,le⟩ := hy
    have free : y.1≠epoch.tree.fresh+1 := by omega
    refine ⟨?_,ne,?_⟩
    · change Function.update (terminal epoch x).tree.extents z.1 _ y.1=_
      rw [Function.update_of_ne ne]
      change Function.update epoch.tree.extents (epoch.tree.fresh+1) _ y.1=_
      rw [Function.update_of_ne free];exact linked
    · change y.1≤epoch.tree.fresh+2;omega
  have prev : ChildOK after z.1 (site c x z).entry.data := (retrace (powers c.tag) x before []).1
  have added : ChildOK after z.1 (epoch.tree.fresh+1,x) := by
    have small := v.limit _ active
    have ne : epoch.tree.fresh+1≠z.1 := by omega
    refine ⟨?_,ne,?_⟩
    · change Function.update (terminal epoch x).tree.extents z.1 _ (epoch.tree.fresh+1)=_
      rw [Function.update_of_ne ne]
      exact Function.update_self ..
    · change epoch.tree.fresh+1≤epoch.tree.fresh+2;omega
  have left : ChildOK after z.1 (one epoch c x z o) := by unfold one;split <;> assumption
  have right : ChildOK after z.1 (two epoch c x z o) := by unfold two;split <;> assumption
  refine ⟨Function.update_self ..,before.fit (powers c.tag) x left right room fit_,?_⟩
  intro j hj
  change j<epoch.tree.fresh+2
  rcases fresh _ hj with h|h
  · exact (v.limit _ h).trans_le (Nat.le_add_right ..)
  · omega

theorem Done.checked (done : Done c post m b epoch fb x source z nextZ a' k w')
    (old : Ready c m h epoch fb source z a w) (v : Checked c epoch z)
    (room : z.2.arity<2*degree c.exponent) :
    Checked post (Split.inserted c epoch x) nextZ := by
  have next := done.ready.root_
  by_cases hit : order c x 1 z=.eq
  · rw [inserted_hit old.root_ v.cached hit] at next ⊢
    have eq : z=nextZ := eq_of_heq (Sentinels.Symbolic.Root.live.inj (old.root_.symm.trans next)).2
    subst nextZ
    refine ⟨v.extent,v.members.weaken ?_,?_⟩
    · intro y h
      exact ⟨h.1,h.2.1,h.2.2.trans (Nat.le_succ _)⟩
    · intro i hi
      rcases done.fresh _ hi with prev|same
      · exact (v.limit _ prev).trans_le (Nat.le_succ _)
      · exact (same.2 hit).elim
  obtain ⟨l,eq,_⟩ := single epoch x (order c x 1 z) room
  have prev := (retrace (powers c.tag) x v.members []).1.2.2
  have ne : (site c x z).entry.data.1≠epoch.tree.fresh+1 := Nat.ne_of_lt (Nat.lt_succ_of_le prev)
  rw [inserted old.root_ v.cached ne rfl hit eq] at next ⊢
  have shape : (z.1,l)=nextZ := eq_of_heq (Sentinels.Symbolic.Root.live.inj next).2
  subst nextZ
  exact bumped v old.active room eq (fun i hi => (done.fresh i hi).imp_right And.left)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

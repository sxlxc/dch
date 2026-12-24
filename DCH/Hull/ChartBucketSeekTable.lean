module

public import DCH.Hull.ChartBucketSeekFirstParent
import Mathlib.Tactic

/-! Structural ownership needed to modify any bottom-level parent.
Every old child can be read outside the two routing arenas and child
spine. The alignment is for all children, prior to choosing a key. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open NavigationChildren (Cell cells Spine)
open NavigationSpliceRepack (externalHeap localKept hide)
open PairPage (Seat Named)
open scoped Classical

abbrev Entry := Sentinels.Symbolic.RecordKeys.Item Named
def store (c : Config) (z : Parent) := (tree c 1 z).2
def focusAt (c : Config) (z : Parent) (x : Leaf) :=
  Page.Focus.named c.tag (treeNamed c.tag 0) (site c x z)

structure Layout where
  descriptor : ℕ
  header : ℕ
  ordinary : List ℕ
  history : List ℕ
  children : List Cell
  slot : ℕ → ℕ

def Layout.kept (a : Layout) (r : ℕ) (h : Rows 6) :=
  Arena.clearedRows (Arena.clearedRows (externalHeap h a.children) a.ordinary)
    (r::a.descriptor::a.header::a.history)

def Layout.mask (a : Layout) (r : ℕ) :=
  r::a.descriptor::a.header::(a.history++a.ordinary++cells a.children)

theorem Layout.outside (a : Layout) (r : ℕ) (h : Rows 6) {j} (free : j∉a.mask r) :
    (a.kept r h).lookup j=h.lookup j := by
  simp only [Layout.mask,List.mem_cons,List.mem_append,not_or] at free
  simp [Layout.kept,externalHeap,Arena.clearedRows_lookup,free.1,free.2.1,free.2.2.1,
    free.2.2.2.1.1,free.2.2.2.1.2,free.2.2.2.2]

theorem Layout.subset (a : Layout) (r : ℕ) (h : Rows 6) : Preserves (a.kept r h) h := by
  intro j row rd
  exact localKept _ _ _ _ (localKept _ _ _ _ (localKept _ _ _ _ rd))

theorem Layout.mono (a : Layout) (r : ℕ) {h k : Rows 6} (before : Preserves h k) :
    Preserves (a.kept r h) (a.kept r k) := hide (hide (hide before _) _) _

def Located (c : Config) (h : Rows 6) (fb : Row) (slot : ℕ→ℕ) (p : Cell) (e : Entry) :=
  ∃y,e=PairPage.item c y ∧ Seat c h fb y (slot y.1) ∧
    HierarchySeekMachine.Held (Arena.project h) (c.page y.1) 3 (.ptr p.descriptor)

structure Table (c : Config) (h q : Rows 6) (fb : Row) (z : Parent) (a : Layout) : Prop where
  resident : ∃v n,NavigationRepack.Resident (externalHeap h a.children) (c.page z.1) a.descriptor a.header v n
    a.ordinary a.history
  spine : Spine h a.children
  head : ∃row,h.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children
  distinct : (a.children.map Cell.descriptor).Nodup
  measured : a.children.length=z.2.arity
  ordinary : a.ordinary.length≤1+12*z.2.arity
  history : a.history.length≤4+6*NavigationTraversal.count (store c z).dir
  live : ∀j∈a.mask (c.page z.1),j∈h.keys
  keys : Preserves q (a.kept (c.page z.1) h)
  canonical : NavigationTraversal.Canonical (store c z).dir
  alignment : List.Forall₂ (Located c (a.kept (c.page z.1) h) fb a.slot)
    a.children (PageCollectMachine.items (store c z).dir)

def Editable (c : Config) (h q : Rows 6) (fb : Row) : (k : ℕ) → Sentinels.Symbolic.Tree (k+1) → Prop
  | 0,z => ∃a,Table c h q fb z a
  | k+1,t => Well (k+1) (Editable c h q fb k) t.2.dir

variable {c : Config} {h q : Rows 6} {fb : Row} {k : ℕ} {t : Sentinels.Symbolic.Tree (k+1)}

theorem table (old : Editable c h q fb k t) (x : Leaf) : ∃a,Table c h q fb (bottom c x k t) a := by
  induction k with
  | zero => exact old
  | succ k ih =>
    rw [Editable] at old
    exact ih (retrace (Sentinels.Symbolic.powers c.tag) x old []).1

theorem splitAt {α β} {R : α→β→Prop} {cs : List α} {xs ys : List β} {e : β}
    (rel : List.Forall₂ R cs (xs++e::ys)) :
    ∃pre p post,cs=pre++p::post ∧ List.Forall₂ R pre xs ∧ R p e ∧ List.Forall₂ R post ys := by
  induction xs generalizing cs with
  | nil =>
    cases rel with
    | cons item tail => exact ⟨[],_,_,rfl,.nil,item,tail⟩
  | cons x xs ih =>
    cases rel with
    | cons item tail =>
      obtain ⟨pre,p,post,rfl,left,here,right⟩ := ih tail
      exact ⟨_::pre,p,post,rfl,.cons item left,here,right⟩

open NavigationRepairFocus (prior following)
theorem cut {z : Parent} {a : Layout} (old : Table c h q fb z a) (x : Leaf) :
    let f := focusAt c z x
    let rel := Located c (a.kept (c.page z.1) h) fb a.slot
    ∃pre p post,a.children=pre++p::post ∧ List.Forall₂ rel pre (prior f.path) ∧
      rel p f.entry ∧ List.Forall₂ rel post (following f.path) := by
  have named := Page.seek_named c.tag (treeNamed c.tag 0) x z.2.dir []
  simp only [List.map_nil] at named
  have focus_ : ((store c z).dir.seek (Key.named c.tag x) []).ret.1=focusAt c z x :=
    congrArg (fun u => u.ret.1) named
  have eq := (NavigationRepairFocus.edit_order (Key.named c.tag x) (store c z) old.canonical
    (focusAt c z x).entry (focusAt c z x).entry).1
  rw [focus_] at eq
  have align := old.alignment
  rw [eq] at align
  exact splitAt align

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up

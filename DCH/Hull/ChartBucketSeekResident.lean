module

public import DCH.Hull.ChartBucketSeekStart
import Mathlib.Tactic

/-! A complete root-to-leaf descent on the positive-height resident
index. Both the starting page word and its navigation handle are the
ones already carried by a represented chart. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open HierarchySeekMachine (Handles Stored Held steps)
open BucketMemory.Native.Historical (Preserves SideAt)
open Registry.Native (fresh)
open scoped Classical

def program : Prog := .seq null_ start walk
def tree (c : Config) (k : ℕ) (t : Sentinels.Symbolic.Tree k) := treeNamed c.tag k t
def expense (N : ℕ) (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree k) :=
  11+cost N (Key.named c.tag x) k (tree c k t)
def count (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree k) :=
  steps (Key.named c.tag x) k (tree c k t)

variable {c : Config} {h q : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m : Fleet} {i N : ℕ} {w : Word}

structure Reached (c : Config) (fb : Row) (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1))
    (x : Leaf) (i : ℕ) (s u : Mem) : Prop where
  path : ∃a slot ids,Started s a ∧
    Found (Locate.addr c) slot fb c.tag (k+1) (tree c (k+1) t) i (Key.named c.tag x) a u ids

theorem Reached.previous {s u t x} (done : Reached c fb k t x i s u) : Preserves s.heap u.heap := by
  obtain ⟨_,_,_,initial,post⟩ := done.path
  exact fun j row rd => post.kept _ _ (initial.prev j row rd)

theorem run (limit : PageKeyMachine.clock=N) (s : Mem)
    (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (t : Sentinels.Symbolic.Tree (k+1)) (root : epoch.tree.root=.live (k+1) t)
    (x : Leaf) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (pin 22)=.ptr i) (atNode : s.reg (pin 20)=c.root)
    (side : s.reg (pin 21)=w) :
    ∃u,program.Runs s u (expense N c x (k+1) t) (s.size+1+count c x (k+1) t) ∧
      Reached c fb k t x i s u ∧ Archive c u.heap m epoch q fb ∧
      Stream.Stable c u.heap m epoch fb w := by
  obtain ⟨_,dir,_,_⟩ := old.index.routing.rows
  have nav := ready.index.hierarchy
  simp only [root,Root.named,Directory,Locate.Stored] at dir nav
  obtain ⟨slot,rep⟩ := nav
  obtain ⟨a,first,init_⟩ := start_runs s
  have promoted := rep.mono (NavigationSpliceRepack.projected init_.prev)
  have point := init_.point
  rw [side] at point
  have whole := top promoted point
  have addr : a.reg (pin 20)=.ptr (Locate.addr c (k+1) (tree c (k+1) t)) := by
    rw [init_.page,atNode,dir.1];rfl
  have arg : a.reg (pin 19)=.ptr (patch slot (k+1) (fresh s.heap) (k+1) (tree c (k+1) t)) := by
    simp [patch,init_.slot]
  obtain ⟨u,ids,second,path⟩ := lifted limit a old.fallback ((input.mono old.reads).mono init_.prev) whole
    addr arg (init_.arg.trans query) init_.first init_.zero
  have both := Routine.seq_runs null_ first second
  have done : Reached c fb k t x i s u := ⟨a,_,ids,init_,path⟩
  refine ⟨u,both.mono le_rfl (max_le (Nat.le_add_right ..) (Nat.add_le_add_right first.output_size _)),
    done,LeafPage.lift_archive old done.previous,Split.Log.extended ready done.previous⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek

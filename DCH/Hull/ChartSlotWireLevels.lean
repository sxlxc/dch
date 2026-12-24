module

public import DCH.Hull.ChartSlotWireSides
import Mathlib.Tactic

/-! After the two merger creations, install the two downward occurrence links of every visible point. The pre-existing child blocks and all merger-directory rows survive unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

variable {S T : Finset Point} {l r child leaf root : ℕ}

open Merger.Physical (Cell)

theorem base_order (a : ∀x∈X,x.base=d.base x.point)
    (b : ∀x∈Y,x.base=d.base x.point) (same : X.map Cell.point=Y.map Cell.point) :
    X.map Cell.base=Y.map Cell.base := by
  have one : X.map Cell.base=(X.map Cell.point).map d.base := by
    rw [List.map_map];exact List.map_congr_left a
  have two : Y.map Cell.base=(Y.map Cell.point).map d.base := by
    rw [List.map_map];exact List.map_congr_left b
  rw [one,two,same]

structure Wired (H K : Rows 9) (d : JoinDelete.Physical.Directory) (S T : Finset Point)
    (A B : List Vertex) (l r child leaf root : ℕ) where
  intermediate : Rows 9
  fork : JoinFork.Joined H intermediate d S T l r child leaf root
  edit : Scanned intermediate K (fork.lower++fork.upper)
  lowerCopy : (fork.lowerCache.a++fork.lowerCache.b).map Cell.base=(A++B).map Cell.base
  upperCopy : (fork.upperCache.a++fork.upperCache.b).map Cell.base=fork.lower.map Cell.base
  low : ∀y∈fork.lower,Matched K (pair A B) y ∧ word K y.addr 2=some (.ptr child)
  high : ∀y∈fork.upper,Matched K (pair fork.lower []) y ∧ word K y.addr 2=some (.ptr root)

theorem Wired.kept (q : Wired H K d S T A B l r child leaf root) {i : ℕ}
    (hit : i∈[root,child,leaf]) : K.lookup i=q.intermediate.lookup i :=
  q.edit.2.1 i (fun mem => q.fork.headerApart hit mem)

theorem Wired.unchanged (q : Wired H K d S T A B l r child leaf root) {i : ℕ}
    (hit : i∈q.fork.lowerCache.rows++q.fork.upperCache.rows) :
    K.lookup i=q.intermediate.lookup i :=
  q.edit.2.1 i (fun mem => q.fork.cacheApart hit mem)

theorem Wired.lowerLevel (q : Wired H K d S T A B l r child leaf root) :
    JoinLevel.Root K child q.fork.childDir l r q.fork.lower :=
  ⟨(q.kept (by simp)).trans q.fork.lowerRoot.data,q.edit.thread q.fork.lowerRoot.level⟩

theorem Wired.parent (q : Wired H K d S T A B l r child leaf root) :
    JoinLevel.Root K root q.fork.topDir child leaf q.fork.upper :=
  ⟨(q.kept (by simp)).trans q.fork.upperRoot.data,q.edit.thread q.fork.upperRoot.level⟩

theorem Wired.extractor (q : Wired H K d S T A B l r child leaf root) :
    JoinFork.EmptyLeaf K leaf := ⟨(q.kept (by simp)).trans q.fork.extractor.header⟩

theorem Wired.extends_ (q : Wired H K d S T A B l r child leaf root) : Extends H K := by
  intro i row rd
  have hit := Finmap.mem_of_lookup_eq_some rd
  have off : i∉(q.fork.lower++q.fork.upper).map Merger.Physical.Cell.addr := by
    rw [List.map_append];intro mem
    exact (List.mem_append.mp mem).elim (fun h => q.fork.lowerCache.output_fresh h hit)
      (fun h => q.fork.upperCache.output_fresh h hit)
  exact (q.edit.2.1 _ off).trans (q.fork.lowerCache.after_ _ _ (q.fork.lowerCache.before i row rd))

def both : Program := .seq 0 (program 12) (program 13)
def twoLevels : Program := .seq 0 JoinFork.twoLevels both

set_option maxRecDepth 4096 in
theorem both_runs (s : Machine) (q : JoinFork.Joined H s.heap d S T l r child leaf root)
    (dis : Disjoint S T) (lhs : Thread H l A) (rhs : Thread H r B)
    (a : JoinVisibility.HullList d H S A) (b : JoinVisibility.HullList d H T B)
    (low_ : s.reg 12=.ptr child) (top : s.reg 13=.ptr root) :
    ∃t,both.Runs s t (9*(A.length+B.length)+69*(UpperChain (S∪T)).length+39) s.size ∧
      Held s t ∧ Nonempty (Wired H t.heap d S T A B l r child leaf root) := by
  have ext := q.lowerCache.before.trans q.lowerCache.after_
  obtain ⟨u,go,fixed,wrote,bottom⟩ := program_runs s 12 (by decide) low_ q.lowerRoot
    (lhs.extend ext) (rhs.extend ext) (ordered q.lowerHull) (sorted_pair a b)
    (lower a b q.lowerHull q.lowerCache dis)
  have off (i) (hi : i∈[root,child,leaf]) : u.heap.lookup i=s.heap.lookup i :=
    wrote.2.1 _ (fun mem => q.headerApart hi (by rw [List.map_append];exact List.mem_append_left _ mem))
  have upperRoot : JoinLevel.Root u.heap root q.topDir child leaf q.upper :=
    ⟨(off _ (by simp)).trans q.upperRoot.data,wrote.thread q.upperRoot.level⟩
  have sort : ∀d,Ordered (pair q.lower [] d) := by
    intro d;cases d
    · exact ordered q.lowerHull
    · exact List.Pairwise.nil
  obtain ⟨t,last,held,edited,high⟩ := program_runs u 13 (by decide) ((fixed 13 (by decide)).trans top)
    upperRoot (wrote.thread q.lowerRoot.level) (wrote.thread q.extractor.thread)
    (ordered q.upperHull) sort ((upper q.lowerHull q.upperHull q.upperCache).more wrote)
  have full := Routine.seq_runs 0 go last
  have size : u.size=s.size := congrArg Finset.card wrote.1
  have m := congrArg List.length q.lowerHull.points
  have n := congrArg List.length q.upperHull.points
  simp only [List.length_map] at m n
  refine ⟨t,full.mono ?_ (by omega),fun i hi => (held i hi).trans (fixed i hi),
    ⟨s.heap,q,wrote.append edited,?copy₁,?copy₂,?_,high⟩⟩
  case copy₁ =>
    refine base_order q.lowerOrigins.points (fun x h => (List.mem_append.mp h).elim
      (a.handles x) (b.handles x)) ?_
    rw [List.map_append,List.map_append,q.lowerCache.ready.left,q.lowerCache.ready.right,a.points,b.points];rfl
  case copy₂ =>
    refine base_order q.upperOrigins.points q.lowerHull.handles ?_
    rw [List.map_append,q.upperCache.ready.left,q.upperCache.ready.right,q.lowerHull.points]
    have emp : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun p hp => Finset.notMem_empty p (upperVertices_subset _ (mem_upperChain.mp hp)))
    exact (congrArg (UpperChain (S∪T) ++ ·) emp).trans (List.append_nil _)
  · simp only [cost,pair,ite_false,ite_true,Bool.false_eq_true,List.length_nil]
    omega
  · intro y hy
    have off : y.addr∉q.upper.map Merger.Physical.Cell.addr :=
      fun hit => q.disjointLevels (List.mem_map_of_mem hy) hit
    exact ⟨edited.matched off (bottom _ hy).1,by
      rw [word,FingerTree.Code.read,edited.2.1 _ off];exact (bottom _ hy).2⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire

module

public import DCH.Hull.ChartBucketSeekRun
import Mathlib.Tactic

/-! Both branches pay for the actual child walk, arena sweeps, packing,
and historical navigation rebuilds from the size of the edited store. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open scoped Classical

theorem packSize (fallback : Entry) (xs : List Entry) (n : ℕ) :
    NavigationTraversal.count (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs n).ret.dir≤
      3*xs.length+1 := by
  have eq := NavigationCanonical.measured (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs n).ret.dir
  rw [NavigationCanonical.pack_items] at eq
  split at eq
  · rw [List.length_singleton] at eq;omega
  · omega

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {fs : List Record} {j time peak : ℕ}

theorem fitSize {l} (cached : Cached epoch.tree.extents 1 z) (eq : fixed c epoch x z o=.one l) :
    NavigationTraversal.count (namedSide c l).dir≤3*(entries c epoch x z o).length+1 := by
  have room : z.2.arity<2*degree c.exponent := by
    by_contra! full
    obtain ⟨_,_,split_⟩ := pair epoch x o full
    rw [eq] at split_;contradiction
  have name := named (c:=c) cached x o
  rw [eq] at name
  unfold changed at name
  rw [NavigationRepairFocus.fits _ _ _ _ _ room] at name
  have packed : (Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o) (entries c epoch x z o)
      (z.2.arity+1)).ret=namedSide c l := BTree.Growth.one.inj name
  rw [←packed];apply packSize

theorem splitSize {l h} (cached : Cached epoch.tree.extents 1 z) (eq : fixed c epoch x z o=.two l h) :
    let es := entries c epoch x z o
    let g := degree c.exponent
    NavigationTraversal.count (namedSide c l).dir+NavigationTraversal.count (namedSide c h).dir≤
      3*es.length+2 ∧ 2*g≤z.2.arity := by
  have full : 2*degree c.exponent≤z.2.arity := by
    by_contra! room
    obtain ⟨_,split_,_⟩ := single epoch x o room
    rw [eq] at split_;contradiction
  let es := entries c epoch x z o
  let g := degree c.exponent
  have name := named (c:=c) cached x o
  rw [eq] at name
  unfold changed at name
  rw [NavigationRepairFocus.overflow _ _ _ _ _ full] at name
  have left_ : (Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o) (es.take g) g).ret=
      namedSide c l := (BTree.Growth.two.inj name).1
  have right_ : (Sentinels.Symbolic.RecordKeys.Store.pack (hi c epoch x z o) (es.drop g) (z.2.arity+1-g)).ret=
      namedSide c h := (BTree.Growth.two.inj name).2
  refine ⟨?_,full⟩
  rw [←left_,←right_]
  have left := packSize (lo c epoch x z o) (es.take g) g
  have right := packSize (hi c epoch x z o) (es.drop g) (z.2.arity+1-g)
  have len := congrArg List.length (List.take_append_drop g es)
  rw [List.length_append] at len
  change _≤3*es.length+2
  omega

theorem repair_price (cached : Cached epoch.tree.extents 1 z) (p : Prepared c post epoch fb x z o a r u)
    (done : Repaired c post epoch fb x z o a r j u v time peak) :
    time≤31000*(z.2.arity+1)+25000 ∧ peak≤u.size+30*(z.2.arity+1)+32 := by
  have len : (entries c epoch x z o).length=z.2.arity+1 := p.length
  have budget := p.budget
  have pre : r.pre.length≤z.2.arity := by
    have measure := p.wired.length_eq.trans p.length
    simp only [Splice.descriptors,List.length_append,List.length_map,List.length_cons] at measure
    omega
  rcases done with ⟨l,eq,_,_,rfl,rfl⟩|⟨l,h,eq,_,_,rfl,rfl⟩
  · have size := fitSize cached eq
    unfold fitTime fitSpace
    omega
  · obtain ⟨size,g⟩ := splitSize cached eq
    have sum := congrArg List.length (List.take_append_drop (degree c.exponent) (entries c epoch x z o))
    rw [List.length_append] at sum
    unfold splitTime splitSpace NavigationPublishSplit.work NavigationPublishSplit.footprint
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up

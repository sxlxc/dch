module

public import DCH.Parametric.SeparatedEpoch
import Mathlib.Tactic

/-! Retained records of the online symbolic hierarchy. Two source
points suffice to encode every historical edge, including the
unbounded cases. A binary directory separator stores two such edges.
Line incidence and extent words include these constant-size records. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open BTree Parametric Maintenance
open scoped Classical

def Page.items {α : Type*} : Page α→List (Item α)
  | .tip e => [e]
  | .fork _ _ _ _ l r => l.items++r.items

theorem Page.items_real {α β : Type*} (f : α→β) (tag : Point→ℕ) (η : ℝ) (p : Page α) :
    (p.real f tag η).page.entries=p.items.map (Item.real f tag η) := by
  induction p <;> simp_all [Page.real,Directory.page,BTree.Page.entries,items]

def Page.dirUnits {α : Type*} : Page α→ℕ
  | .tip _ => 4
  | .fork _ _ _ _ l r => 6+l.dirUnits+r.dirUnits

theorem Page.units_real {α β : Type*} (f : α→β) (tag : Point→ℕ) (η : ℝ) (p : Page α) :
    Addressed.dirWords (p.real f tag η) = p.dirUnits := by
  induction p <;> simp_all [Page.real,Addressed.dirWords,dirUnits]

def nodes : (h : ℕ)→Tree h→List ℕ
  | 0,t => [t.1]
  | h+1,t => t.1::t.2.dir.items.flatMap (fun c => nodes h c.data)

def routeUnits : (h : ℕ)→Tree h→ℕ
  | 0,_ => 17
  | h+1,t => 18+t.2.dir.dirUnits+(t.2.dir.items.map (fun c => routeUnits h c.data)).sum

theorem nodes_real (tag : Point→ℕ) (η : ℝ) (h) (t : Tree h) :
    Addressed.labels h (realTree tag η h t)=nodes h t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Addressed.labels,realTree,Store.real,BTree.Store.entries,Page.items_real,List.flatMap_map,
      Item.real,ih,nodes]

theorem units_real (tag : Point→ℕ) (η : ℝ) (h) (t : Tree h) :
    Addressed.routeWords h (realTree tag η h t)=routeUnits h t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Addressed.routeWords,realTree,Store.real,BTree.Store.entries,Page.items_real,Page.units_real,
      List.map_map,Function.comp_def,Item.real,ih,routeUnits]

def Root.nodes : Root→List ℕ | .empty => [] | .live h t => Symbolic.nodes h t
def Root.routeUnits : Root→ℕ | .empty => 1 | .live h t => Symbolic.routeUnits h t

theorem Root.nodes_real (tag : Point→ℕ) (η : ℝ) (r : Root) :
    (r.real tag η).labels=r.nodes := by cases r with | empty => rfl | live h t => exact Symbolic.nodes_real ..

theorem Root.units_real (tag : Point→ℕ) (η : ℝ) (r : Root) :
    (r.real tag η).routeWords=r.routeUnits := by cases r with | empty => rfl | live h t => exact Symbolic.units_real ..

/-- Sixteen words cover a key or pair of tagged edge records in a
directory, extent, or line-activity slot. The resident heaps retain
their original point and registry representation. -/
def Mutable.words {H D} (hp : VerticalHeap H D) (s : Mutable H) (issued : ℕ) :=
  16*(12*issued+s.tree.root.routeUnits+2)+
    ∑ u ∈ s.tree.root.nodes.toFinset, Seed.words hp (s.db.heaps u)

theorem Mutable.words_real {H D} (hp : VerticalHeap H D) (s : Mutable H) (issued : ℕ) (tag : Point→ℕ) (η : ℝ) :
    s.words hp issued ≤ 16*mutableWords hp (s.real tag η) issued := by
  change 16*(12*issued+s.tree.root.routeUnits+2)+_≤16*(12*issued+(s.tree.root.real tag η).routeWords+2+_)
  simp only [Root.units_real,Root.nodes_real,State.real,Mutable.real]
  omega

theorem projection_space {H D} (hp : VerticalHeap H D) (e : Columns.Dictionary.Key ↪o Columns.Dictionary.Key)
    (s : Maintenance.Mutable (H×H)) (n : ℕ) :
    mutableWords hp (Relabel.mutable e s) n≤mutableWords (Relabel.both hp e) s n := by
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro u _
  simp only [Seed.words,Relabel.mutable,Relabel.buckets,Relabel.store,Relabel.both,Relabel.size_map]
  omega

end DCH.IntervalTree.Sentinels.Symbolic

namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament IntervalTree IntervalTree.Maintenance Lifted
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D}
  {V : Type} {E : ℕ→ℕ} {hp : VerticalHeap V E} {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}
  {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}

theorem SymbolicTrace.space (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256≤j) :
    s.outer.words+idx.words hp ps.length≤1000000*(hp.factor+A.factor+(BlockState.primary hs).factor+1)*(ps.length+2^j+1) := by
  obtain ⟨η,⟨c⟩⟩ := r.comparison.exists
  have reach := c.history.volume.1.entries.1
  have limit := reach.space big
  have count := reach.counts.1
  have orig := s.outer.words_bound big
  have real_ := idx.words_real hp ps.length tag η
  rw [c.project] at real_
  have second := real_.trans (Nat.mul_le_mul_left _ (Sentinels.Symbolic.projection_space hp _ _ _))
  rw [List.length_map] at count limit
  change c.other.outer.words + mutableWords _ c.other.index c.other.outer.epoch.count ≤
    20000*((2*hp.factor+2)+A.factor+(BlockState.primary hs).factor+1)*(ps.length+2^j+1) at limit
  rw [count] at limit
  rw [r.plain.volume.1.entries.1.counts.1] at orig
  have cap := (Nat.le_add_left ..).trans limit
  have scaled := second.trans (Nat.mul_le_mul_left 16 cap)
  nlinarith only [orig,scaled,Nat.zero_le (A.factor*ps.length),Nat.zero_le (A.factor*2^j),
    Nat.zero_le ((BlockState.primary hs).factor*ps.length),Nat.zero_le ((BlockState.primary hs).factor*2^j),
    Nat.zero_le (hp.factor*ps.length),Nat.zero_le (hp.factor*2^j),Nat.zero_le A.factor,
    Nat.zero_le hp.factor,Nat.zero_le (BlockState.primary hs).factor,Nat.zero_le ps.length,Nat.zero_le (2^j)]

end DCH.Parametric.Outer.Catalog

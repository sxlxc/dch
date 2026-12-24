module
public import DCH.Unified.Merger.SpineCore.PinComplete
public import DCH.Unified.Merger.DisjointCoreFront.ReadDamage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

structure Turn (S T : Finset Point) where
  e : EdgeEquality S T ∅
  i : EdgeEquality T S ∅
  same : i.point = e.point
  slope : Opens e i

variable {w u : Turn S T}

theorem same_edge {a b p q : Point} (ab : Adjacent (upperVertices S) a b)
    (pq : Adjacent (upperVertices S) p q) (eq : a = p ∨ b = q) : a = p ∧ b = q := by
  apply Prod.mk.inj
  by_contra ne
  have lt := ab.2.2.1
  have gt := pq.2.2.1
  rcases edges_ordered upperVertex_x_injective ab pq ne with le|le <;>
    rcases eq with rfl|rfl <;> order

theorem at_column {a b : Point} {e : EdgeEquality S T G}
    (ab : Adjacent (upperVertices S) a b) (m : e.point.1 ∈ Icc a.1 b.1) :
    a = e.l ∧ b = e.r := by
  apply Prod.mk.inj
  by_contra ne
  rcases edges_ordered upperVertex_x_injective ab e.edge ne with le|le
  · exact e.column.1.not_ge (m.2.trans le)
  exact e.column.2.not_ge (le.trans m.1)

theorem Turn.left_le (eq : w.e.l = u.e.l) : u.e.point.1 ≤ w.e.point.1 := by
  have same := (same_edge w.e.edge u.e.edge (.inl eq)).2
  have a := Compare.on_line w.e.edge.2.2.1 w.e.along
  rw [eq,same] at a
  have b := Compare.on_line u.e.edge.2.2.1 u.e.along
  have d := Compare.on_line u.i.edge.2.2.1 u.i.along
  have lim := upperEdge_support u.i.edge _ w.i.inner
  rw [w.same] at lim
  rw [u.same] at d
  by_contra! bad
  unfold edgeHeight at a b d lim
  nlinarith [mul_pos (sub_pos.mpr u.slope) (sub_pos.mpr bad)]

theorem Turn.right_le (eq : w.i.r = u.i.r) : w.e.point.1 ≤ u.e.point.1 := by
  have same := (same_edge w.i.edge u.i.edge (.inr eq)).1
  have a := Compare.on_line w.i.edge.2.2.1 w.i.along
  rw [w.same,eq,same] at a
  have b := Compare.on_line u.e.edge.2.2.1 u.e.along
  have d := Compare.on_line u.i.edge.2.2.1 u.i.along
  have lim := upperEdge_support u.e.edge _ w.e.inner
  rw [u.same] at d
  by_contra! bad
  unfold edgeHeight at a b d lim
  nlinarith [mul_pos (sub_pos.mpr u.slope) (sub_pos.mpr bad)]

theorem Turn.left_iff : w.e.l = u.e.l ↔ w.e.point.1 = u.e.point.1 := by
  refine ⟨fun e => le_antisymm (Turn.left_le e.symm) (Turn.left_le e),fun e => ?_⟩
  exact (at_column w.e.edge (e ▸ Ioo_subset_Icc_self w.e.column : u.e.point.1 ∈ _)).1

theorem Turn.right_iff : w.i.r = u.i.r ↔ w.e.point.1 = u.e.point.1 := by
  refine ⟨fun e => le_antisymm (Turn.right_le e) (Turn.right_le e.symm),fun e => ?_⟩
  have col := Ioo_subset_Icc_self w.i.column
  rw [w.same,e,←u.same] at col
  exact (at_column w.i.edge (e:=u.i) col).2

end Cross

end DCH.Unified.Merger.SpineCore.Init

module

public import DCH.Columns.Tree
public import DCH.Merger.BaseUpdate
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! A predecessor/successor search on a monotone Boolean test. Payloads
contain the two adjacent points, so testing visibility at a visited record
uses bounded work. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open RBTree RBNode Merger

abbrev Tree := RBNode Neighbors
def key (r : Neighbors) := r.point.1
abbrev order := compareOn key

/-- The representation permits discarded, still-stored inputs to be absent
from the tree. All and only the strict upper vertices have a record. -/
structure Rep (t : Tree) (S : Finset Point) : Prop where
  wf : t.WF order
  valid : ∀ r ∈ t, r.Valid S
  complete : ∀ p ∈ upperVertices S, ∃ r ∈ t, r.point = p

theorem Rep.size_le {t S} (rep : Rep t S) : t.size ≤ S.card := by
  classical
  let L := t.toList.map (fun r => r.point)
  have nd : L.Nodup := List.pairwise_map.mpr <| rep.wf.out.1.toList_sorted.imp
    (fun {a b} h eq => (compare_lt_iff_lt.mp (show compare (key a) (key b) = .lt from h.1)).ne
      (congrArg Prod.fst eq))
  have hsub : L.toFinset ⊆ S := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact upperVertices_subset _ (rep.valid _ (RBNode.mem_toList.mp hr)).vertex
  simpa [List.toFinset_card_of_nodup nd,L,RBNode.size_eq] using Finset.card_le_card hsub

theorem Rep.depth_le {t S} (rep : Rep t S) : t.depth ≤ 2*(S.card+1).log2 := by
  have h := rep.wf.depth_bound
  have le : (t.size+1).log2 ≤ (S.card+1).log2 := (Nat.le_log2 (by omega)).mpr
    ((Nat.log2_self_le (by omega)).trans (Nat.succ_le_succ rep.size_le))
  omega

/-- True searches for the greatest match (a prefix), false for the least
match (a suffix). Both cases read a single child at each internal node. -/
def boundary (last : Bool) (test : Neighbors → Bool) : Tree → Option Neighbors × ℕ
  | .nil => (none,1)
  | .node _ l v r =>
    let hit := test v
    let (q,n) := if hit == last then boundary last test r else boundary last test l
    (if hit then q.or (some v) else q,n+1)

def Best (last : Bool) (test : Neighbors → Bool) (t : Tree) (result : Option Neighbors) : Prop :=
  (∀ r ∈ result, r ∈ t ∧ test r = true) ∧
    ∀ r ∈ t, test r = true → ∃ b ∈ result, if last then key r ≤ key b else key b ≤ key r

theorem boundary_spec {t : Tree} (ord : t.Ordered order) (last : Bool) (test : Neighbors → Bool)
    (mono : ∀ a ∈ t, ∀ b ∈ t, key a < key b →
      (if last then test b = true → test a = true else test a = true → test b = true)) :
    Best last test t (boundary last test t).1 := by
  induction t with
  | nil => simp [Best,boundary]
  | node c l k r il ir =>
    obtain ⟨al,ar,lo,ro⟩ := (RBNode.Ordered.eq_2 .. ▸ ord)
    have left (a) (ha : a ∈ l) : key a < key k := compare_lt_iff_lt.mp ((All_def.mp al) a ha).1
    have right (b) (hb : b ∈ r) : key k < key b := compare_lt_iff_lt.mp ((All_def.mp ar) b hb).1
    simp only [mem_node] at mono
    obtain ⟨fl,gl⟩ := il lo (fun a ha b hb => mono a (.inr (.inl ha)) b (.inr (.inl hb)))
    obtain ⟨fr,gr⟩ := ir ro (fun a ha b hb => mono a (.inr (.inr ha)) b (.inr (.inr hb)))
    clear il ir
    cases last <;> cases hit : test k <;>
      simp only [reduceIte,Bool.false_eq_true] at mono gl gr <;>
      simp [boundary,hit,Best,mem_node] <;>
      first
      | (cases he : (boundary false test l).1 <;>
          simp_all only [Option.mem_def,Option.some.injEq] <;> grind)
      | (cases he : (boundary true test r).1 <;>
          simp_all only [Option.mem_def,Option.some.injEq] <;> grind)

theorem boundary_cost (last : Bool) (test : Neighbors → Bool) (t : Tree) :
    (boundary last test t).2 ≤ t.depth+1 := by
  induction t with
  | nil => exact le_rfl
  | node c l k r il ir =>
    cases last <;> cases e : test k <;> simp [boundary,e,depth] <;> omega

end DCH.Incremental

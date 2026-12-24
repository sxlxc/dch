module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SiteFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open PhysMergerFinal.BackChain
open scoped Classical

def Ends.writeRows (a : Ends) : Finset ℕ :=
  (a.pre.toList ++ a.post.toList ++ a.first.toList ++ a.last.toList ++ a.top.toList).toFinset

theorem Ends.lookup_patch {a : Ends} {i : ℕ} (off : i ∉ a.writeRows) (field : Fin 10) (h : Heap) :
    (a.patch field h).lookup i = h.lookup i := by
  have noneq : a.pre ≠ some i ∧ a.post ≠ some i ∧ a.first ≠ some i ∧
      a.last ≠ some i ∧ a.top ≠ some i := by simpa [Ends.writeRows] using off
  simp only [Ends.patch, updField_lookup_ne _ _ noneq.1, updField_lookup_ne _ _ noneq.2.1,
    updField_lookup_ne _ _ noneq.2.2.1, updField_lookup_ne _ _ noneq.2.2.2.1,
    updField_lookup_ne _ _ noneq.2.2.2.2]

def Segment.writeRows (z : Segment) : Finset ℕ :=
  Reindex.updateRows z.updates ∪ ((Anchor.batch z.fresh).map Prod.fst).toFinset ∪ z.ends.writeRows

theorem Segment.result_agrees (z : Segment) (field : Fin 10) (h : Heap) (xs : Finset ℕ)
    (sep : Disjoint xs z.writeRows) : Agrees h (z.result field h) xs := by
  intro i m
  have off : i ∉ z.writeRows := fun n => Finset.disjoint_left.mp sep m n
  have ends : i ∉ z.ends.writeRows := fun n => off (Finset.mem_union_right _ n)
  have anchor : ∀ a, (i,a) ∉ Anchor.batch z.fresh := by
    intro a hit
    exact off (Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hit))))
  have reindex : ∀ u ∈ z.updates, u.row ≠ i := by
    intro u hit eq
    exact off (Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (eq ▸ List.mem_map_of_mem hit))))
  rw [Segment.result, Ends.lookup_patch ends, Anchor.away anchor, Reindex.away reindex]

end DCH.Unified.Merger.DisjointCoreBack

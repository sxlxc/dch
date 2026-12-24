module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginResidual
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

variable {a b c d : Heap}

theorem rotate (sp : Split h a (b ∪ (c ∪ (d ∪ f))))
    (second : b.Disjoint (c ∪ (d ∪ f))) (third : c.Disjoint (d ∪ f))
    (fourth : d.Disjoint f) :
    Split h c (d ∪ (a ∪ (b ∪ f))) ∧ d.Disjoint (a ∪ (b ∪ f)) := by
  have both : Split h a (b ∪ ((c ∪ d) ∪ f)) := by rwa [Finmap.union_assoc]
  obtain ⟨right,left⟩ := rows_disjoint_union_right.mp third
  obtain ⟨cut,q,r⟩ := both.rotate (by rwa [Finmap.union_assoc])
    (rows_disjoint_union_left.mpr ⟨left,fourth⟩)
  have clear := rows_disjoint_union_left.mp cut.sep
  exact ⟨⟨by rw [cut.eq,Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨right,clear.1⟩⟩,clear.2⟩

theorem rotate_back (sp : Split h c (d ∪ (a ∪ (b ∪ f)))) (sep : d.Disjoint (a ∪ (b ∪ f)))
    (lo : a.Disjoint (b ∪ f)) (hi : b.Disjoint f) :
    Split h a (b ∪ (c ∪ (d ∪ f))) ∧ b.Disjoint (c ∪ (d ∪ f)) ∧
    c.Disjoint (d ∪ f) ∧ d.Disjoint f := by
  obtain ⟨first,second⟩ := rotate sp sep lo hi
  exact ⟨first,second,rows_disjoint_union_right.mpr
    ⟨(rows_disjoint_union_right.mp sp.sep).1,(rows_disjoint_union_right.mp
      (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp sp.sep).2).2).2⟩,
    (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp sep).2).2⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish

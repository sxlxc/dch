module

public import DCH.Merger.Machine.ScanPivotDynamicEdgeBlocks
import Mathlib.Tactic

/-! Read both exterior handles at the ranked detachment. The two previously held neighbors consumed by the margin calls are the ones omitted from publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical

namespace Gaps
open GuardIndex
variable {S T V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {source : CandidateTable V} {dest : CandidateTable T} {lo hi : Point} {v : SpliceView}
  {a b p q : SiteEnd S V G} {hist : Sites table a b} {part : hist.Local p q}
  {old : Opposite (K:=K) source hist.bands}
  {m n : HeldSegment S K source} {result next : List (HeldSegment S K dest)}
local notation "Segment" => HeldSegment S K source

variable {u z : Option (HeldSegment S K source)}

theorem surround (fr : FringeInput part old v lo hi T)
    (cut : Ranked v p.point q.point old.blocks result next part.before.spans part.after.spans)
    (left : Left v p.point old.blocks u) (right : Right v q.point old.blocks z) :
    ∃xs mid ys,old.blocks=xs++(u.toList++(mid++(z.toList++ys))) ∧
      (∀m∈xs,m.b.point.1≤lo.1) ∧ (∀n∈ys,hi.1≤n.a.point.1) ∧
      Historical.Published xs ys result next := by
  obtain ⟨pre,post,⟨gone,split,_⟩,published,i,j⟩ := cut
  obtain ⟨front,body,back,order,_⟩ := part.cut_archive old
  obtain ⟨xs,first,l,before⟩ := before_block fr front
    (by intro x mem;rw [order];exact List.mem_append_left _ mem) left
  obtain ⟨ys,last,r,after⟩ := after_block fr back
    (by intro x mem;rw [order];exact List.mem_append_right _ (List.mem_append_right _ mem)) right
  rw [first,last,List.append_assoc] at order
  obtain ⟨head,tail⟩ := List.append_inj (order.symm.trans split) (by omega)
  simp only [←List.append_assoc] at tail
  have end_ : ys=post := List.append_inj_right' tail (by omega)
  exact ⟨xs,_,ys,order,l,r,by rw [head,end_];exact published⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

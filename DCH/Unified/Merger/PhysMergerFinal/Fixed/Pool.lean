module
public import DCH.Unified.Merger.PhysMergerFinal.Reuse
import Mathlib.Tactic

/-! Inputs from different edits can share a column, for example during
a priority change. A nonvertical line contains at most one point in
each column. The marks on that line therefore form a separated set. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
variable {U : Finset Point} {t : Params}

theorem pool_triples (C : Tie.Coding U) (code : C.send = Tie.image t.2) :
    NoThreeCollinear ((Tie.pool U).image C.send) := by
  intro l p hp q hq v hv lp lq lv
  let A := (Tie.pool U).filter fun m => OnLine l (C.send m)
  have separated : Tie.Separate A := by
    intro a ma b mb col side
    obtain ⟨i,u⟩ := Finset.mem_filter.mp ma
    obtain ⟨j,w⟩ := Finset.mem_filter.mp mb
    have x : (C.send b).1 = (C.send a).1 := by
      rw [code]
      change b.x + (if b.side then t.2.2.1 else 0) = a.x + (if a.side then t.2.2.1 else 0)
      rw [col,side]
    exact C.injective j i (Prod.ext x (w.symm.trans ((congrArg (dual l) x).trans u)))
  have member (p : Point) (m : p ∈ (Tie.pool U).image C.send) (hit : OnLine l p) :
      p ∈ A.image C.send := by
    obtain ⟨a,mem,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem,hit⟩)
  exact (C.general A (Finset.filter_subset ..) separated).triples l p (member _ hp lp)
    q (member _ hq lq) v (member _ hv lv) lp lq lv

theorem restrict_triples {V : Finset Point} (a : NoThreeCollinear V) (sub : U ⊆ V) :
    NoThreeCollinear U :=
  fun l p mp q mq v mv => a l p (sub mp) q (sub mq) v (sub mv)

theorem both_triples (I J : Inputs) (K G : Finset Point) :
    ∀ᶠ t in levels, NoThreeCollinear ((painted t I K).points ∪ (painted t J G).points : Finset Point) := by
  let V := I.points ∪ J.points
  filter_upwards [supported V] with t hyp
  obtain ⟨_,C,code⟩ := hyp
  have inside (A : Inputs) (H : Finset Point) (sub : A.points ⊆ V) :
      (painted t A H).points ⊆ (Tie.pool ((Tie.guards t.1).full V)).image C.send := by
    rw [painted,PosState.painted_eq A H code,C.all]
    exact Finset.image_subset_image (Tie.within _ (Tie.confined _ sub))
  have sub := Finset.union_subset (inside I K Finset.subset_union_left)
    (inside J G Finset.subset_union_right)
  exact restrict_triples (pool_triples C code) sub

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start

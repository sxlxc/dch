module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Walls
import Mathlib.Tactic

/-! Between different clipped runs, at most one raw lane vertex disappears
in a single splice. For disjoint chords, the two facing endpoints are
distinct separators, so at least one remains on the new lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open Set
variable {x y : Data} {r : ℕ} {d : Bool} {V T : Finset Point} {H : Finset Shortcut}
  {k j : Shortcut} {q : Point} {τ : Params}

/-- An uncut vertex still present between two vertices clipped by different cuts. -/
def Separated (T : Finset Point) (H : Finset Shortcut) :=
  ∀ k ∈ H, ∀ j ∈ H, k ≠ j → ∀ p ∈ T, ∀ q ∈ T, p.1 < q.1 →
    k.height p.1 < p.2 → j.height q.1 < q.2 →
      ∃ a ∈ T, a.1 ∈ Ioo p.1 q.1 ∧ a.2 ≤ k.height a.1 ∧ a.2 ≤ j.height a.1

/-- Separation before the splice requires one surviving vertex, allowing
arbitrary new vertices below the old roof. A lane with just one shortcut
satisfies this even if both of its defining endpoints are historical. -/
def Separators (V : Finset Point) (H : Finset Shortcut) :=
  ∀ k ∈ H, ∀ j ∈ H, k ≠ j → ∀ p ∈ upperClosure V, ∀ q ∈ upperClosure V, p.1 < q.1 →
    k.height p.1 < p.2 → j.height q.1 < q.2 →
      ∀ pivot : Point, ∃ a ∈ V, a ≠ pivot ∧ a.1 ∈ Ioo p.1 q.1 ∧
        a.2 ≤ k.height a.1 ∧ a.2 ≤ j.height a.1

theorem Separators.after (old : Separators V H)
    (shrink : upperClosure T ⊆ upperClosure V)
    (left : ∃ pivot : Point, ∀ a ∈ V, a ≠ pivot → a ∈ T) : Separated T H := by
  obtain ⟨pivot,survive⟩ := left
  intro k mk j mj ne p mp q mq lt kp jq
  obtain ⟨a,ma,diff,hit⟩ := old k mk j mj ne _ (shrink (subset_upperClosure _ mp))
    _ (shrink (subset_upperClosure _ mq)) lt kp jq pivot
  exact ⟨a,survive _ ma diff,hit⟩

private theorem strict_clip (l : k.left ∈ upperVertices V) (r : k.right ∈ upperVertices V)
    (m : p ∈ upperClosure V) (above : k.height p.1 < p.2) :
    p.1 ∈ Ioo k.left.1 k.right.1 := by
  have ext : p.1 ∈ k.extent (upperClosure V) := by
    obtain ⟨y,le,mem⟩ := m
    exact ⟨y,above.le.trans le,mem⟩
  rw [k.extent_of_vertices l r] at ext
  refine ⟨lt_of_le_of_ne ext.1 ?_,lt_of_le_of_ne ext.2 ?_⟩
  · intro eq
    apply above.not_ge
    rw [←eq]
    simpa [Shortcut.height] using
      (upperVertex_top l (show (k.left.1,p.2) ∈ upperClosure V by rwa [eq]))
  intro eq
  apply above.not_ge
  rw [eq,Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne'),add_sub_cancel]
  exact upperVertex_top r (show (k.right.1,p.2) ∈ upperClosure V by rwa [←eq])

theorem Separators.of_chords (apart : (H : Set Shortcut).PairwiseDisjoint
    (fun k => k.extent (upperClosure V)))
    (ends : ∀ k ∈ H, k.left ∈ upperVertices V ∧ k.right ∈ upperVertices V) :
    Separators V H := by
  intro k mk j mj ne p mp q mq lt kp jq pivot
  obtain ⟨kl,kr⟩ := ends k mk
  obtain ⟨jl,jr⟩ := ends j mj
  have lp := strict_clip kl kr mp kp
  have rq := strict_clip jl jr mq jq
  have gap : k.right.1 < j.left.1 := by
    have dis : Disjoint (Icc k.left.1 k.right.1) (Icc j.left.1 j.right.1) := by
      rw [←k.extent_of_vertices kl kr,←j.extent_of_vertices jl jr]
      exact apart mk mj ne
    by_contra! bad
    have order := lp.1.trans (lt.trans rq.2)
    exact Set.disjoint_left.mp dis
      (show max k.left.1 j.left.1 ∈ Icc k.left.1 k.right.1 from
        ⟨le_max_left ..,max_le k.ordered.le bad⟩)
      ⟨le_max_right ..,max_le order.le j.ordered.le⟩
  by_cases same : k.right = pivot
  · refine ⟨_,upperVertices_subset _ jl,fun h => gap.ne (by rw [h,same]),
      ⟨lp.2.trans gap,rq.1⟩,?_,?_⟩
    · exact le_of_not_gt fun bad => gap.asymm ((strict_iff_inside kl kr jl).mp bad).2
    exact le_of_not_gt fun bad => lt_irrefl _ ((strict_iff_inside jl jr jl).mp bad).1
  refine ⟨_,upperVertices_subset _ kr,same,⟨lp.2,gap.trans rq.1⟩,?_,?_⟩
  · exact le_of_not_gt fun bad => lt_irrefl _ ((strict_iff_inside kl kr kr).mp bad).2
  exact le_of_not_gt fun bad => gap.asymm ((strict_iff_inside jl jr kr).mp bad).1

def SpacedCuts (x : Data) (d : Bool) (I : Inputs) (K : Finset Point) :=
  ∀ᶠ τ in levels, Separators ((painted τ I K).side d).toFinset (x.family τ d)

theorem SpacedCuts.of_chords (lay : HistoricalLayout x r I K u h)
    (chords : Chords x d) : SpacedCuts x d I K := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  filter_upwards [lay.logical.cert,TieBookWrapper.padded lay.logical.legal K] with τ cert pad
  have dir := cert.directions d
  apply Separators.of_chords dir.apart
  intro k mk
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  exact (cut_vertices live.graph dir pad.legal chords mc ev).2.2

theorem SpacedCuts.transfer (info : SpacedCuts x d I K)
    (a : HistoricalLayout x r I K u h) (b : HistoricalLayout y r I K u h) : SpacedCuts y d I K := by
  filter_upwards [info] with τ ok
  have sub : y.family τ d ⊆ x.family τ d := by
    intro k mk
    obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
    obtain ⟨z,mz,l,t⟩ := a.cut_fields b mc
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,mz,by
      simpa only [Cut.symbolic,l,t] using ev⟩)
  exact fun k mk j mj => ok k (sub mk) j (sub mj)

end DCH.Unified.Merger.PhysMergerFinal.Finish

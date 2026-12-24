module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Across
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
import Mathlib.Tactic

/-! A crossing of the clipped roof on a raw edge exposes its earlier locator for use by the sweep. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}

open DisjointCoreCreate.Bridge (Consecutive)
variable {a : Loc}
private theorem same_side {u v z : Point} {sc : Shortcut}
    (left : sc.height u.1 < u.2) (right : sc.height v.1 < v.2)
    (hit : z ∈ segment ℝ u v) : sc.height z.1 < z.2 := by
  obtain ⟨α,β,hα,hβ,sum,eq⟩ := hit
  rw [←eq]
  change sc.height (α*u.1+β*v.1) < α*u.2+β*v.2
  rw [show sc.height (α*u.1+β*v.1) = α*sc.height u.1 + β*sc.height v.1 by
    rw [show α = 1 - β by linarith]
    unfold Shortcut.height
    ring]
  rcases hα.eq_or_lt with h|h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left left.le hα)
      (mul_lt_mul_of_pos_left right (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left left h)
    (mul_le_mul_of_nonneg_left right.le hβ)


theorem west_open {e : EdgeEquality S T H} {v : Point}
    (surf : Ribbon.Surface x sd f τ T H) (ma : a ∈ x.lane sd)
    (edge : Adjacent (upperVertices T) (a.eval τ) v)
    (hit : e.point ∈ segment ℝ (a.eval τ) v) :
    Ribbon.Exposed (x.lane sd) a := by
  by_cases c : a.shortcut = none
  · exact .inl c
  have mv := mem_upperChain.mpr edge.2.1
  rw [←surf.lane.chain.order] at mv
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mv
  obtain ⟨mid,pre,post,eq,_⟩ := surf.lane.pin.between surf.lane.chain ma mb edge.2.2.1
  obtain ⟨q,pair⟩ : ∃ q, Consecutive (x.lane sd) a q := by
    cases mid with
    | nil => exact ⟨_,_,_,eq⟩
    | cons v vs => exact ⟨v,_,vs ++ b::post,eq⟩
  refine .inr ⟨q,.inl pair,fun same => ?_⟩
  have adj := pair.eval surf.lane.chain.order
  have next : q.eval τ = b.eval τ := upperVertex_x_injective adj.2.1 edge.2.1
    (le_antisymm (adj.2.2.2 _ edge.2.1 edge.2.2.1) (edge.2.2.2 _ adj.2.1 adj.2.2.1))
  obtain ⟨i,own⟩ := Option.ne_none_iff_exists'.mp c
  obtain ⟨k,mk,rfl⟩ := surf.lane.pin.owner _ ma _ own
  obtain ⟨sc,ev,lt⟩ := (surf.owners _ ma _ mk).mp own
  obtain ⟨sc',ev',gt⟩ := (surf.owners _ pair.mem.2 _ mk).mp (same.trans own)
  obtain rfl := Option.some.inj (ev'.symm.trans ev)
  change sc'.height (q.eval τ).1 < (q.eval τ).2 at gt
  rw [next] at gt
  have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  have mem : e.point ∈ clippedRegion (upperClosure T) H := closed.closure_eq ▸ e.facing.1
  rw [←surf.region] at mem
  exact (same_side lt gt hit).not_ge ((mem_clippedRegion.mp mem).2 _
    (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mk,ev⟩)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked

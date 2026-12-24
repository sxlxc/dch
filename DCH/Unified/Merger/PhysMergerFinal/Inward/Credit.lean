module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Runs
import Mathlib.Tactic

/-! Count the edited vertices against the actual insertion packet. Each
stationary vertex passed by the two-finger scan leaves the interior of
the opposite hull and releases a unit of the historical phase potential. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set
variable {S T : Finset Point} {xs ys : List Loc} {x y z : ℝ} {g : Gate}
  {loc out : Point → Loc} {a b c d : Point}
open Historical
variable {V : Finset Point} {H : Finset Shortcut} {i j : SiteEnd S V H}
  {view : SpliceView} {l r : Point} {packet : List Point} {rows : List Loc}

def Covered (east : Bool) (lo hi x z : ℝ) :=
  ∀ v, axis east x < axis east v → axis east v < axis east z → v ∈ Ioo lo hi

theorem covered {lo hi : ℝ} (range : axis east z ≤ axis east (if east then hi else lo)) :
    Covered east lo hi (if east then lo else hi) z := by
  intro w h k
  have next := k.trans_le range
  cases east <;> simp [axis] at h next <;> exact ⟨by assumption,by assumption⟩

private theorem outside_now {v : ℝ} (above : Before east S T x z)
    (a : axis east x < axis east v) (b : axis east v < axis east z) :
    roof (UpperChain T) v < roof (UpperChain S) v := by
  have pos := above _ ⟨a,b⟩
  rw [reflected_roof,reflected_roof] at pos
  exact pos

theorem edited_count (sound : (Band.normal i j).Sound (discretize V H))
    (edit : view.Valid V T) (left : view.leftEnd = some l) (right : view.rightEnd = some r)
    (range : Covered east i.point.1 j.point.1 x z) (above : Before east S T x z) :
    (between east T x z).card ≤ view.fresh.length := by
  have sub : between east T x z ⊆ view.fresh.toFinset := by
    intro v mv
    obtain ⟨mem,start,stop⟩ := Finset.mem_filter.mp mv
    have inside := range v.1 start stop
    have pos := outside_now above start stop
    obtain ⟨p,mp,lo⟩ := (closure_iff_roof.mp (endpoint_mem i)).1.1
    obtain ⟨q,mq,hi⟩ := (closure_iff_roof.mp (endpoint_mem j)).1.2
    have prior : (v.1,roof (UpperChain S) v.1) ∈ upperClosure (discretize V H) :=
      closure_iff_roof.mpr ⟨⟨⟨p,mp,lo.trans inside.1.le⟩,q,mq,inside.2.le.trans hi⟩,
        sound.2 _ (Ioo_subset_Icc_self inside)⟩
    rw [discretize_exact] at prior
    have local_ : ¬ (v.1 ≤ l.1 ∨ r.1 ≤ v.1) := by
      intro off
      have now := (edit.guard_fiber (z:=(v.1,roof (UpperChain S) v.1)) left right off).mp prior
      exact pos.not_ge (closure_iff_roof.mp (mem_clippedRegion.mp now).1).2
    have lo' := lt_of_not_ge fun h => local_ (.inl h)
    have hi' := lt_of_not_ge fun h => local_ (.inr h)
    have inPatch := patch_member edit left right
      (mem_upperChain.mpr (mem_vertexFinset.mp mem)) ⟨lo'.le,hi'.le⟩
    simp only [SpliceView.patch,left,right,Option.toList_some,List.mem_append,
      List.mem_singleton] at inPatch
    rcases inPatch with (rfl|m)|rfl
    · exact (lt_irrefl _ lo').elim
    · exact List.mem_toFinset.mpr m
    exact (lt_irrefl _ hi').elim
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem stationary_count (sound : (Band.normal i j).Sound (discretize V H))
    (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (range : Covered east i.point.1 j.point.1 x z) (above : Before east S T x z)
    (old new : Finset Point) (csp : ℕ) :
    (between east S x z).card ≤
      intervalWeight S (phaseDrop S V T old new csp) i.point.1 j.point.1 := by
  let W := between east S x z
  have mem {v} (hit : v ∈ W) := mem_vertexFinset.mp (Finset.mem_filter.mp hit).1
  have total : (∑ v ∈ S, if v ∈ W then 1 else 0) = W.card := by
    rw [←Finset.sum_filter]
    have eq : S.filter (fun v => v ∈ W) = W := by
      ext v
      simp only [Finset.mem_filter,and_iff_right_iff_imp]
      exact fun h => upperVertices_subset _ (mem h)
    simp [eq]
  change W.card ≤ _
  rw [←total]
  apply Finset.sum_le_sum
  intro v hv
  by_cases hit : v ∈ W
  · obtain ⟨_,start,stop⟩ := Finset.mem_filter.mp hit
    have inside := range _ start stop
    have pos := outside_now above start stop
    rw [←RoofSite.vertex_height (mem hit)] at pos
    rw [ite_eq_left hit,ite_eq_left inside]
    exact exposed_credit old new csp hv (former_interior sound gp dis v (mem hit) inside)
      (fun h => pos.not_ge (closure_iff_roof.mp (interior_subset h)).2)
  simp [hit]

theorem payload_count {lo hi : ℝ}
    (shape : rows.map (Loc.eval τ) = closedPart (UpperChain S) lo hi)
    (range : Covered east lo hi x z) : (between east S x z).card ≤ rows.length := by
  have sub : between east S x z ⊆ (rows.map (Loc.eval τ)).toFinset := by
    intro v mv
    obtain ⟨mem,start,stop⟩ := Finset.mem_filter.mp mv
    rw [shape,List.mem_toFinset]
    exact List.mem_filter.mpr ⟨mem_upperChain.mpr (mem_vertexFinset.mp mem),
      decide_eq_true (Ioo_subset_Icc_self (range _ start stop))⟩
  exact (Finset.card_le_card sub).trans (by simpa using List.toFinset_card_le (rows.map (Loc.eval τ)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward

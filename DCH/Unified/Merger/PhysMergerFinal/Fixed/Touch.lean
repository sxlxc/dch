module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Live
import Mathlib.Tactic

/-! If a removed supporting edge or expired cut still meets a ray, the new contact lies in the replacement slice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}

theorem touches {k : Shortcut} (edit : v.Valid V T)
    (left : v.leftEnd = some l) (right : v.rightEnd = some r)
    (shrink : upperClosure T ⊆ upperClosure V)
    (gone : ¬ k.effective T) (center : k.height v.old.1 ≤ v.old.2)
    (touch : p.2 = k.height p.1) (live : p ∈ upperClosure T) (off : p ∉ T) :
    p.1 ∈ Set.Ioo l.1 r.1 ∧ p.2 = roof (UpperChain T) p.1 := by
  have here := closure_iff_roof.mp live
  have top : p.2 = roof (UpperChain T) p.1 := by
    refine le_antisymm here.2 ?_
    rw [touch]
    exact SpliceView.closure_below_inactive gone (show (p.1,roof (UpperChain T) p.1) ∈
      upperClosure T from closure_iff_roof.mpr ⟨here.1,le_rfl⟩)
  have diff {u} (mem : u ∈ upperVertices T) : p.1 ≠ u.1 := by
    intro eq
    have same : p = u := Prod.ext eq (by rw [top,eq,RoofSite.vertex_height mem])
    exact off (same.symm ▸ upperVertices_subset _ mem)
  have a := (edit.anchor_present (.inl left)).2
  have b := (edit.anchor_present (.inr right)).2
  refine ⟨⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩,top⟩
  · intro le
    have old := edit.old_left_link left
    exact gone ⟨_,a,SpliceView.above_intermediate k (le.lt_of_ne (diff a))
      old.2.2.1 (shrink live) old.2.1.1 old.1 touch.ge center⟩
  intro ge
  have old := edit.old_right_link right
  exact gone ⟨_,b,SpliceView.above_intermediate k old.2.2.1
    (ge.lt_of_ne (diff b).symm) old.1.1 (shrink live) old.2.1 center touch.ge⟩

theorem expired_touch {k : Shortcut} (edit : v.Valid V T)
    (left : v.leftEnd = some l) (right : v.rightEnd = some r)
    (shrink : upperClosure T ⊆ upperClosure V)
    (active : k.effective V) (gone : ¬ k.effective T)
    (touch : p.2 = k.height p.1) (live : p ∈ upperClosure T) (off : p ∉ T) :
    p.1 ∈ Set.Ioo l.1 r.1 ∧ p.2 = roof (UpperChain T) p.1 := by
  obtain ⟨u,vert,above⟩ := active
  have eq : u = v.old := by
    by_contra ne
    exact gone ⟨u,Historical.retained_vertex edit vert ne,above⟩
  subst u
  exact touches edit left right shrink gone above.le touch live off

theorem raw_touch {a b : Point} (edit : v.Valid V T)
    (left : v.leftEnd = some l) (right : v.rightEnd = some r)
    (shrink : upperClosure T ⊆ upperClosure V)
    (edge : Adjacent (upperVertices V) a b) (removed : a = v.old ∨ b = v.old)
    (touch : p.2 = edgeHeight a b p.1) (live : p ∈ upperClosure T) (off : p ∉ T) :
    p.1 ∈ Set.Ioo l.1 r.1 ∧ p.2 = roof (UpperChain T) p.1 := by
  let k : Shortcut := ⟨a,b,edge.2.2.1⟩
  have gone : ¬ k.effective T := by
    rintro ⟨u,vert,above⟩
    exact above.not_ge (upperEdge_support edge _ (shrink vert.1))
  apply touches edit left right shrink gone _ touch live off
  change edgeHeight a b v.old.1 ≤ v.old.2
  rcases removed with rfl|rfl
  · simp [edgeHeight]
  have nz := (sub_pos.mpr edge.2.2.1).ne'
  simp [edgeHeight,edgeSlope,div_mul_cancel₀ _ nz]

theorem meet_on {a b : Loc} (hit : line.exitAt τ p)
    (one : a ∈ line.hitA) (two : b ∈ line.hitB) (lt : (a.eval τ).1 < (b.eval τ).1) :
    p.2 = edgeHeight (a.eval τ) (b.eval τ) p.1 := by
  obtain ⟨u,mu,at_⟩ := hit
  obtain rfl := Option.some.inj ((show line.hitA = some u from mu).symm.trans one)
  rw [show line.hitB = some b from two] at at_
  obtain ⟨nz,rfl⟩ := at_
  dsimp only [edgeHeight,edgeSlope]
  field_simp [(sub_pos.mpr lt).ne',nz]
  simp only [homMeet,homCross,homLine]
  ring

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start

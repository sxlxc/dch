module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLinked
import Mathlib.Tactic

/-! An equality cannot occur on either raw segment of a deeply hidden edit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

theorem segment_high {l r p : Point} {k : Shortcut} (left : k.height l.1 < l.2)
    (right : k.height r.1 < r.2) (along : p ∈ segment ℝ l r) :
    k.height p.1 < p.2 := by
  obtain ⟨u,v,hu,hv,sum,rfl⟩ := along
  have pos : 0 < u*(l.2-k.height l.1) + v*(r.2-k.height r.1) := by
    rcases hu.eq_or_lt with eq|lt
    · rw [←eq,zero_add] at sum
      simpa [←eq,sum] using sub_pos.mpr right
    exact add_pos_of_pos_of_nonneg (mul_pos lt (sub_pos.mpr left))
      (mul_nonneg hv (sub_nonneg.mpr right.le))
  change k.height (u*l.1 + v*r.1) < u*l.2 + v*r.2
  unfold Shortcut.height at pos ⊢
  linear_combination pos - (k.left.2 - edgeSlope k.left k.right * k.left.1)*sum

theorem no_meet {l r : Point} {k : Shortcut}
    (safe : k.Local (upperClosure T) (upperClosure S))
    (left : k.height l.1 < l.2) (right : k.height r.1 < r.2)
    (edge : Adjacent (upperVertices S) l r) {H : Finset Shortcut}
    (e : EdgeEquality S T H) (meet : e.point ∈ upperClosure T) (end_ : l = e.l ∨ r = e.r) :
    False := by
  have pair : (l,r) = (e.l,e.r) := by
    by_contra ne
    rcases edges_ordered upperVertex_x_injective edge e.edge ne with le|le
    · rcases end_ with rfl|rfl
      · exact edge.2.2.1.not_ge le
      exact e.edge.2.2.1.not_ge le
    rcases end_ with rfl|rfl
    · exact e.edge.2.2.1.not_ge le
    exact edge.2.2.1.not_ge le
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have high := segment_high left right e.along
  exact high.not_ge ((safe _ meet _ e.inner rfl high.le).elim (fun lt => lt.le) And.left)

theorem side_for {p : Point} {A : Inputs} {d d' : Bool}
    (dis : Disjoint A.left.toFinset A.right.toFinset)
    (m : p ∈ (A.side d).toFinset) (n : p ∈ (A.side d').toFinset) : d = d' := by
  cases d <;> cases d'
  · rfl
  · exact (Finset.disjoint_left.mp dis m n).elim
  · exact (Finset.disjoint_left.mp dis n m).elim
  rfl

theorem no_source {A : Inputs} {k : Shortcut} {z : SiteData}
    (pad : TieBookWrapper.Padded I A) (cert : Certificate τ A x)
    (site : z ∈ x.archive d) (own : z.owner = some o)
    (safe : k.Local (upperClosure (A.side (!b)).toFinset) (upperClosure (A.side b).toFinset))
    (left : k.height (l.eval τ).1 < (l.eval τ).2)
    (right : k.height (r.eval τ).1 < (r.eval τ).2)
    (pair : Bridge.Consecutive (x.lane b) l r) :
    o.leftSrc ≠ l ∧ o.rightSrc ≠ r := by
  have edge := pair.eval ((cert.directions b).source.trans (pad.legal.side_canonical b))
  obtain ⟨_,_,leftSrc,rightSrc,e,f,point,west,east,_⟩ := (cert.directions d).crossings _ site o own
  have before : o.leftSrc.eval τ = e.l := by rw [←leftSrc];exact west.2.1
  have after : o.rightSrc.eval τ = f.r := by rw [←rightSrc];exact east.2.1
  constructor
  · intro eq
    rw [eq] at before
    have side : b = d := side_for pad.apart (upperVertices_subset _ edge.1)
      (by rw [before];exact upperVertices_subset _ e.edge.1)
    subst b
    exact no_meet safe left right edge e (point.symm ▸ f.inner) (.inl before)
  intro eq
  rw [eq] at after
  have side : b = !d := side_for pad.apart (upperVertices_subset _ edge.2.1)
    (by rw [after];exact upperVertices_subset _ f.edge.2.1)
  subst b
  rw [Bool.not_not] at safe
  exact no_meet safe left right edge f (point ▸ e.inner) (.inr after)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

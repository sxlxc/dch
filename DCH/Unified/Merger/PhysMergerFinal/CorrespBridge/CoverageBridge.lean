module
public import DCH.Unified.Merger.SpineBack.Fringe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open Set DCH.Merger DisjointCore PerturbCmp SpineBack SpineCore SpineCore.Init Historical Overlay
open TieBookWrapper (Heap)

theorem former_of_unedited_side {old x : Data} {τ : Params} {A B : Inputs}
    {side : Bool} {v : Point}
    (live : v ∈ ClippedChain (B.side (!side)).toFinset (x.family τ (!side)))
    (preserved : ∀ p : Point, p.1 = v.1 →
      p ∈ ClippedChain (B.side (!side)).toFinset (x.family τ (!side)) →
      p ∈ ClippedChain (A.side (!side)).toFinset (old.family τ (!side)))
    (zone : v.1 ∈ forwardZone (A.side side).toFinset (A.side (!side)).toFinset
      (old.family τ (!side))) :
    Former (A.side side).toFinset (A.side (!side)).toFinset (old.family τ (!side)) v :=
  ⟨preserved _ rfl live,zone⟩

/-- A vertex on the unchanged chain survives every old shortcut whose height
stays at or above the vertex in its column. -/
theorem former_of_unchanged_chain {old : Data} {τ : Params} {A B : Inputs} {side : Bool} {v : Point}
    (unchanged : (B.side (!side)).toFinset = (A.side (!side)).toFinset)
    (vertex : v ∈ upperVertices (B.side (!side)).toFinset)
    (clear : ∀ k ∈ old.family τ (!side), v.2 ≤ k.height v.1)
    (zone : v.1 ∈ forwardZone (A.side side).toFinset (A.side (!side)).toFinset
      (old.family τ (!side))) :
    Former (A.side side).toFinset (A.side (!side)).toFinset (old.family τ (!side)) v := by
  rw [unchanged] at vertex
  have inside := mem_clippedRegion.mpr ⟨vertex.1,clear⟩
  exact ⟨⟨inside,fun _ ha _ hb seg =>
    vertex.2 (mem_clippedRegion.mp ha).1 (mem_clippedRegion.mp hb).1 seg⟩,zone⟩

private theorem containing_cell_unique {old : Data} {c : Columns} {a : ℝ}
    (order : Ordered old c) {z y : SiteData}
    (mz : z ∈ spine old) (my : y ∈ spine old)
    (iz : a ∈ Ico (c.lo z) (c.hi z)) (iy : a ∈ Ico (c.lo y) (c.hi y)) : z = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp my
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (iy.1.not_gt (iz.2.trans_le (List.pairwise_iff_getElem.mp order.sorted i j hi hj lt))).elim
  · subst j
    rfl
  · exact (iz.1.not_gt (iy.2.trans_le (List.pairwise_iff_getElem.mp order.sorted j i hj hi gt))).elim

/-- A carried contact keeps its old history range, cell address and cache port. -/
structure FringeSurvival (side : Bool) (old x : Data) (τ : Params) (A B : Inputs) (c : Columns)
    (prior h : Heap) (d : Bool) (v : Loc) (z : SiteData) : Prop where
  counterpart : ∃ a ∈ old.lane d, a.eval τ = v.eval τ ∧ CarriedContact side old x τ A B d a v ∧
    (∃ P : PairAt τ A old d, (a.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1) ∧
    (∃ y ∈ spine old, (a.eval τ).1 ∈ Ico (c.lo y) (c.hi y) ∧ y.addr = z.addr) ∧
    ∀ row, prior.lookup a.cache = some row → ∃ q, h.lookup v.cache = some q ∧ q 8 = row 8

theorem FringeSurvival.survivor {side old x τ A B c prior h d v z}
    (a : FringeSurvival side old x τ A B c prior h d v z) (order : Ordered old c) :
    Survivor side old x τ A B c prior h d v z := by
  obtain ⟨u,mu,eval,contact,span,⟨y,my,inside,addr⟩,cache⟩ := a.counterpart
  exact ⟨u,mu,eval,contact,span,fun cell mc ic =>
    (congrArg SiteData.addr (containing_cell_unique order mc my ic inside)).trans addr,cache⟩

theorem coverage_of_fringe_split {side : Bool} {old x : Data} {w : SpineBack.Window}
    {τ : Params} {A B : Inputs} {c : Columns} {prior h : Heap}
    (order : Ordered old c)
    (splitContacts : ∀ d, ∀ P : PairAt τ B x d, ∀ v ∈ x.lane d,
      PinnedVertex τ B x d v →
      (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
      (v.eval τ).1 ∈ forwardZone (B.side (!d)).toFinset (B.side d).toFinset (x.family τ d) →
      ∀ z ∈ spine x, (v.eval τ).1 ∈ Ico ((Axis.columns τ B x).lo z) ((Axis.columns τ B x).hi z) →
      (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨
      (v ∉ w.clipped d ∧ FringeSurvival side old x τ A B c prior h d v z)) :
    Coverage side old x w τ A B c prior h := by
  intro d P v mem live span zone z mz cell
  exact (splitContacts d P v mem live span zone z mz cell).imp id (fun ⟨off,a⟩ => ⟨off,a.survivor order⟩)

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge

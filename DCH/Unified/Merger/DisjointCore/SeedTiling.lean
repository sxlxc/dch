module
public import DCH.Unified.Merger.DisjointCore.Nested
public import DCH.Merger.ReestablishStreakLog
public import DCH.Merger.ReestablishExtension
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open Set Overlay Historical PerturbCmp Filter Seeding
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}

def InteriorCrossings (S T : Finset Point) :=
  ∀ p ∈ upperHull S, p ∈ upperHull T → InnerSpan (UpperChain T) p.1

theorem segment_tiling {p q : SiteEnd S T G} (cells : HeldSites tab p q)
    (model : RoofSite S T (discretize T G) G p.point.1 q.point.1) :
    SiteBand.Tiling (discretize T G) p.point.1 q.point.1 (cellBands cells) := by
  induction cells with
  | done => exact .nil _
  | @step p q r c rest ih =>
    exact .cons (.ordinary (.normal p q)) ⟨⟨c.clear⟩,fun _ h => (model.restrict le_rfl rest.order).normal_polarity c.clear h⟩
      c.order.1 (ih (model.restrict c.order.1.le le_rfl))

theorem piece_tiling (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (domain : InteriorCrossings S T) (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure T))
    (z : HeldSegment T G tab) :
    SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells) := by
  have inner (e : EdgeEquality S T G) :=
    domain e.point e.front ((front_unchanged cuts e.inner).mp e.facing)
  exact segment_tiling z.cells (model_between gp dis cuts z.a.inner z.b.inner
    (inner z.a) (inner z.b))

/-- Equality endpoints of the archive sit strictly between two adjacent
vertices on each lane. The two cache addresses identify incident vertices. -/
theorem equality_columns (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (domain : InteriorCrossings S T) (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure T))
    (e : EdgeEquality S T G) :
    (∀ v ∈ upperVertices S, v.1 ≠ e.point.1) ∧ (∀ v ∈ upperVertices T, v.1 ≠ e.point.1) := by
  have span := domain e.point e.front ((front_unchanged cuts e.inner).mp e.facing)
  exact ⟨fun _ m => e.no_vertex m,fun _ m => (opposite_avoids e m span gp dis cuts).symm⟩

def Tiled {A B : List Point} {chain : A = UpperChain A.toFinset}
    (a : Directional A B chain) :=
  ∀ z ∈ a.pieces, SiteBand.Tiling (discretize B.toFinset a.out.cuts.toFinset)
    z.a.point.1 z.b.point.1 (cellBands z.cells)

def TiledSeed (J : Inputs) (budget : ℕ) : Prop :=
    ∃ (ok : J.Legal) (a : Directional J.left J.right ok.1) (b : Directional J.right J.left ok.2),
      a.Runs ∧ a.Correct ∧ Tiled a ∧ b.Runs ∧ b.Correct ∧ Tiled b ∧
      a.work + a.energy + seedBank a.last +
        (b.work + b.energy + seedBank b.last) ≤ budget

theorem seed_tiling {I : Inputs} (legal : I.Legal) :
    ∀ᶠ t in levels, TiledSeed (painted t I ∅) (404*(9+I.left.length+I.right.length)) := by
  filter_upwards [seed_geometry I legal,seed_nested legal] with t geom nested
  obtain ⟨pad,⟨ok,a,b,ra,ca,rb,cb,cost⟩,_⟩ := geom
  obtain ⟨l,r,n⟩ := nested
  refine ⟨ok,a,b,ra,ca,fun z _ => piece_tiling pad.general pad.apart
    (fun _ p q => (n.common p q).2) (Directional.Correct.cuts a ca) z,rb,cb,
    fun z _ => piece_tiling ?_ pad.apart.symm
      (fun _ p q => (n.common q p).1) (Directional.Correct.cuts b cb) z,cost⟩
  rw [Finset.union_comm];exact pad.general

end DCH.Unified.Merger.DisjointCore

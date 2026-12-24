module

public import DCH.Merger.InitialExterior
public import DCH.Merger.StaticSelection
import Mathlib.Tactic

/-! All selected pairs of exits survive the simultaneous clipping of
ordinary and exterior streaks, including records on an untouched streak. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅
local notation "G" => MarkerGap S T ∅

theorem outside_mark (c : C) (d : Bool) {p : Point}
    (mark : (p ∈ upperHull S ∧ p ∈ upperHull T) ∨ endpoint (UpperChain T) d=some p)
    (outside : if d then c.origin.1 ≤ p.1 else p.1 ≤ c.origin.1) :
    if d then c.right.1 ≤ p.1 else p.1 ≤ c.left.1 := by
  rcases mark with ⟨s,t⟩|tip
  · have inner : p ∈ upperClosure S := (isClosed_upperClosure S).closure_eq ▸ s.1
    have ne : c.origin.1 ≠ p.1 := by
      intro same
      have cord : (c.origin.1,p.2)=p := Prod.ext same rfl
      have top := upperVertex_top c.rays.vertex (cord ▸ inner)
      have ci : c.origin ∈ interior (upperClosure T) := by simpa [clippedRegion] using c.inside
      obtain ⟨dom,lower⟩ := interior_iff_roof.mp ci
      exact t.2 (interior_iff_roof.mpr ⟨same ▸ dom,top.trans_lt (same ▸ lower)⟩)
    have exit := c.exits_at_equality inner (by simpa [clippedRegion,upperHull] using t)
    cases d with
    | true => exact exit.1 (lt_of_le_of_ne outside ne)
    | false => exact exit.2 (lt_of_le_of_ne outside ne.symm)
  · have strictly := resident_interior c tip
    cases d with
    | true => exact (strictly.not_ge outside).elim
    | false => exact (strictly.not_ge outside).elim

theorem collection_retained (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset) (ord : Q.Pairwise (fun a b => a.origin.1<b.origin.1)) :
    let F := (collection (UpperChain S) (UpperChain T)).map Span.cols
    let V := Q.map Selected.ofCertificate
    let K := (sweepShortcuts F V (UpperChain T)).1.toFinset
    ∃ L : List (PointCertificate S T K), PointCertificate.Maximal L.toFinset ∧ L.Pairwise (fun a b => a.origin.1<b.origin.1) ∧
      L.map Selected.ofCertificate=V := by
  let P := collection (UpperChain S) (UpperChain T)
  let V := Q.map Selected.ofCertificate
  let F := P.map Span.cols
  let f (b : ColumnBand) := gapColumns b.1 b.2 (V.filter (inBand b))
  have ordered : F.Pairwise (fun p q => p.2 ≤ q.1) := List.pairwise_map.mpr (collection_order gp dis)
  have tiled (p : Span) (mem : p ∈ P) := collection_valid gp dis Q maxim ord mem
  have single (b : ColumnBand) (mem : b ∈ F) : ColumnTiling b.1 b.2 (f b) ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=f b := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨(tiled p hp).1.1,(tiled p hp).1.2.1⟩
  have eq := selectBands_eq F V ordered (fun b hb => (single b hb).1.range) (List.pairwise_map.mpr ord)
  obtain ⟨sorted,width,gs,coords⟩ := collect_gaps F f ordered single
  have gsOrd := List.pairwise_map.mp (coords ▸ sorted)
  have all_ := scan_correct gs gsOrd (fun m hm => width _ (coords ▸ List.mem_map_of_mem hm))
  rw [coords,←eq] at all_
  have cut : (sweepShortcuts F V (UpperChain T)).1.toFinset=family gs.toFinset := all_.1
  dsimp only
  change ∃ L : List (PointCertificate S T (sweepShortcuts F V (UpperChain T)).1.toFinset), _
  rw [cut]
  apply retained_list Q maxim ord gs
  intro c hc m hm
  obtain ⟨b,hb,within⟩ := List.mem_flatMap.mp (coords ▸ List.mem_map_of_mem (List.mem_toFinset.mp hm) :
    (m.lo.1,m.hi.1) ∈ F.flatMap f)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨data,ends⟩ := tiled p hp
  have ext := data.1.member within
  by_cases before : c.origin.1 ≤ p.1.1
  · have e : c.right.1 ≤ p.1.1 := outside_mark c true ends.1 before
    exact ⟨fun h => (c.origin_mem.1.trans (c.origin_mem.2.trans (e.trans ext.1))).not_gt h.1,
      fun h => (e.trans ext.1).not_gt h.1⟩
  by_cases after : p.2.1 ≤ c.origin.1
  · have e : p.2.1 ≤ c.left.1 := outside_mark c false ends.2 after
    exact ⟨fun h => (ext.2.2.trans e).not_gt h.2,fun h => (ext.2.2.trans (e.trans (c.origin_mem.1.trans c.origin_mem.2))).not_gt h.2⟩
  let records := V.filter (inBand p.cols)
  have present : Selected.ofCertificate c ∈ records := List.mem_filter.mpr
    ⟨List.mem_map_of_mem (List.mem_toFinset.mp hc),decide_eq_true ⟨lt_of_not_ge before,lt_of_not_ge after⟩⟩
  have no (x : ℝ) (h : AtEnd (f p.cols) x) : x ∉ m.slab :=
    outside_gap data.1.ordered (fun g hg => (data.1.member hg).2.1) h within
  exact ⟨no _ ((gapColumns_ends _ _ records _).mpr (.inr (.inr ⟨_,present,.inl rfl⟩))),
    no _ ((gapColumns_ends _ _ records _).mpr (.inr (.inr ⟨_,present,.inr rfl⟩)))⟩

end DCH.Merger.Exterior

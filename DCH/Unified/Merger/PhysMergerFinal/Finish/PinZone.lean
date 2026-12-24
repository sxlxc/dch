module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinWindow
import Mathlib.Tactic

/-! Every ordinary site is covered by the original forward region of its archive. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

variable {x : Data} {v : Loc} {A : Inputs} {c k : Columns}
  {S V : Finset Point} {H : Finset Shortcut} {a e : SiteEnd S V H}
  {tab : CandidateTable S} {u' : ℝ}
open Exchange (Record inside)

theorem ordinary (sites : Sites tab a e) {r : Record tab V H}
    (mem : r ∈ Exchange.inside sites)
    (pos : u' ∈ Ico r.lo.point.1 r.hi.point.1) :
    u' ∈ Icc a.point.1 e.point.1 ∧ u' ∈ forwardZone S V H := by
  induction sites with
  | done => contradiction
  | @step p q y cell tail ih =>
    have advance (m : r ∈ Exchange.inside tail) :
        u' ∈ Icc p.point.1 y.point.1 ∧ u' ∈ forwardZone S V H := by
      obtain ⟨⟨l,h⟩,zone⟩ := ih m
      exact ⟨⟨cell.width.le.trans l,h⟩,zone⟩
    cases cell with
    | reverse => exact advance mem
    | forward p q arc sound width =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨⟨pos.1,pos.2.le.trans tail.order⟩,sound.2 _ ⟨pos.1,pos.2.le⟩⟩
      exact advance m

theorem in_zone (m : Cross.Model τ A I x c) (P : PairAt τ A x d)
    (mz : z ∈ spine x) (pol : z.polarity = !d) (pos : u' ∈ Ico (c.lo z) (c.hi z)) :
    u' ∈ Icc P.e.point.1 P.f.point.1 ∧
      u' ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) := by
  have my := m.plain mz pol
  obtain ⟨r,mr,corr⟩ := Seek.row_of P.ordinary my
  obtain ⟨le,ri⟩ := m.shape.bounds d _ my _ _ corr.low corr.high
  rw [le,ri] at pos
  exact ordinary P.archive mr pos

theorem strict_inside (m : Cross.Model τ A I x c) (P : PairAt τ A x d)
    (mv : v ∈ x.lane d) (mz : z ∈ spine x) (pol : z.polarity = !d)
    (pos : Selective.Located τ c v z) :
    (v.eval τ).1 ∈ Ioo (c.lo z) (c.hi z) := by
  have vert := Selective.vertex m mv
  have my := m.plain mz pol
  obtain ⟨r,mr,corr⟩ := Seek.row_of P.ordinary my
  have lo := (m.shape.bounds d _ my _ _ corr.low corr.high).1
  refine ⟨pos.1.lt_of_ne ?_,pos.2⟩
  rw [lo]
  cases r.lo with
  | equality i =>
    obtain ⟨a,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi i (P.range i)
    change i.point.1 ≠ _
    rw [←e]
    exact (a.no_vertex vert).symm
  | selected i =>
    have a := upperVertices_subset _ i.rays.vertex
    have b := upperVertices_subset _ vert
    intro eq
    have same := P.strip.gp.columns (Finset.mem_union_left _ a) (Finset.mem_union_right _ b) eq
    exact Finset.disjoint_left.mp P.strip.dis a (same ▸ b)

theorem outer (m : Cross.Model τ A I x c) (P : PairAt τ A x d)
    (mv : v ∈ x.lane d) (mz : z ∈ spine x)
    (pos : Selective.Located τ c v z) (between : (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1)
    (zone : (v.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) :
    z.polarity = !d := by
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) :
      (v.eval τ).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex (Selective.vertex m mv)
  obtain ⟨_,ld,y,my,eq,lt⟩ := Axis.landing P.archive P.ordinary (m.shape.bounds d)
    ⟨between.1,between.2.lt_of_ne (ne P.f)⟩ zone ne
  rw [←m.shape.streams] at my
  obtain ⟨hit,side⟩ := List.mem_filter.mp my
  obtain rfl := Selective.same_column m.shape.order mz hit pos ⟨eq.le.trans ld.le,lt⟩
  exact beq_iff_eq.mp side

theorem was_eligible (m : Cross.Model τ A I x c) (graph : Graph x root h)
    (mv : v ∈ x.lane d) (en : Enabled x v) : PinnedVertex τ A x d v := by
  have side := DisjointCoreFront.lane_side graph mv
  cases tag : v.shortcut with
  | none => exact .inl (Seek.clear_vertex (m.cert.directions d) m.pad.legal mv tag)
  | some i =>
    have mc := graph.shortcut v (inAll mv) i tag
    rw [side] at mc
    obtain ⟨cut,mcut,rfl⟩ := List.mem_map.mp mc
    obtain ⟨u,pair,diff⟩ := en.resolve_left (by simp [tag])
    rw [side] at pair
    exact .inr ⟨_,mcut,_,pair,by rw [tag] at diff;exact diff,tag⟩

theorem recast (m : Cross.Model τ A I x c) (geo : Geometry τ A x h k) :
    Cross.Model τ A I x k :=
  { m with shape := { m.shape with order := geo.order, bounds := geo.bounds } }

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish

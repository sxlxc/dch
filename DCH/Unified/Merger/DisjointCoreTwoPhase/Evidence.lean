module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Settled
public import DCH.Merger.JoinedRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp Overlay
namespace Archive

variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {τ : Params} {p q : SiteEnd S T G}

/-- Sources of the descriptor at an archived cell boundary. For a retained
selection only the facing exit used by this cell has to survive. -/
inductive Evidence (τ : Params) (high : Bool) : BoundRec → SiteEnd S T G → Prop
  | ray {z d a b rt} {c : PointCertificate S T G} (g : Scan.Geometry τ z high d a b c) :
      Evidence τ high (boundary (Scan.finished z high d a b rt) high) (.selected c)
  | contact {z c} {e : EdgeEquality S T G} (g : Crossing.Geometry c high τ e) :
      Evidence τ high (boundary (c.finish z high) high) (.equality e)
  | kept {d V H} {a : PointCertificate S V H} {b : PointCertificate S T G}
      (old : BoundRec.matches τ high d (.selected a)) (point : a.origin = b.origin)
      (exit : (if high then a.left else a.right) = if high then b.left else b.right) :
      Evidence τ high d (.selected b)
  | retained {d V H} {a : EdgeEquality S V H} {b : EdgeEquality S T G}
      (old : BoundRec.matches τ high d (.equality a)) (point : a.point = b.point)
      (vertex : (if high then a.l else a.r) = if high then b.l else b.r)
      (edge : ∀ l ∈ d.line, Adjacent (upperVertices T) (l.a.eval τ) (l.b.eval τ)) :
      Evidence τ high d (.equality b)

theorem Evidence.matches {d : BoundRec} {high : Bool} (h : Evidence τ high d p) :
    d.matches τ high p := by
  cases h with
  | ray g => exact g.matches
  | contact g => exact g.matches
  | kept old point exit =>
    obtain ⟨k,v,l,m,adj,o,e⟩ := old
    exact ⟨k,v.trans point,l,m,adj,o.trans point,exit ▸ e⟩
  | retained old point vertex edge =>
    obtain ⟨k,v,l,m,_,hit⟩ := old
    exact ⟨k,v.trans vertex,l,m,edge l m,point ▸ hit⟩

def ends {p q : SiteEnd S T G} : HeldSites tab p q → List (SiteEnd S T G × SiteEnd S T G)
  | .done _ => []
  | .step (p:=a) (q:=b) _ more => (a,b) :: ends more

def Written (τ : Params) (e : SiteEnd S T G × SiteEnd S T G) (z : SiteData) : Prop :=
  Evidence τ false z.lo e.1 ∧ Evidence τ true z.hi e.2 ∧
  z.inner.map (Loc.eval τ) = closedPart (UpperChain S) e.1.point.1 e.2.point.1

theorem payload (c : HeldCell tab p q) :
    cellPoints c = closedPart (UpperChain S) p.point.1 q.point.1 := by
  cases c with
  | payload a => exact SliceRows.points a.valid.1
  | joined _ _ _ _ _ _ rows => exact rows.points

theorem alignment {xs : List SiteData} (cells : HeldSites tab p q)
    (rows : List.Forall₂ (Written τ) (ends cells) xs) : aligned τ cells xs := by
  induction cells generalizing xs with
  | done => cases rows;rfl
  | step c more ih =>
    rw [ends] at rows
    cases rows with
    | cons h tail =>
      exact ⟨h.1.matches,h.2.1.matches,h.2.2.trans (payload c).symm,ih tail⟩

theorem tiling (cells : HeldSites tab p q)
    (model : RoofSite S T (discretize T G) G p.point.1 q.point.1) :
    SiteBand.Tiling (discretize T G) p.point.1 q.point.1 (cellBands cells) := by
  induction cells with
  | done => exact .nil _
  | @step p q r c more ih =>
    exact .cons (.ordinary (.normal p q))
      ⟨⟨c.clear⟩,fun _ hx => (model.restrict le_rfl more.order).normal_polarity c.clear hx⟩
      c.order.1 (ih (model.restrict c.order.1.le le_rfl))

end Archive

end DCH.Unified.Merger.DisjointCoreTwoPhase

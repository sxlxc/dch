module

public import DCH.Unified.Merger.SiteWorklist.Loop
public import DCH.Merger.TwoPhase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger Set

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H

structure Atlas (S T : Finset Point) (H : Finset Shortcut) where
  read : ℝ → SiteInput S
  decode : Word → SiteEnd S T H
  allowed : Word → Prop
  pool : Entries

namespace Atlas
variable (d : Atlas S T H)

def left (x : Site) := d.decode x.cell.leftBound
def right (x : Site) := d.decode x.cell.rightBound
def band (x : Site) : SiteBand S T H := .ordinary (.normal (d.left x) (d.right x))

structure Fits (x : Site) : Prop where
  l : d.allowed x.cell.leftBound
  r : d.allowed x.cell.rightBound
  pool : x.inner.Sublist d.pool
  order : (d.left x).Ordered (d.right x)
  rows : SiteRows d.read (d.left x).point (d.right x).point (x.inner.map Prod.fst)

def bits (x : Site) (c : ProtectedColoring x.inner.length) :=
  SiteEnd.Bits d.read (d.left x) (d.right x) (x.inner.map Prod.fst)
    (Splitter.ClosedTree.reindex c (List.length_map ..))

/-- Relate the two physical line tests to the two shadow predicates on
the represented candidates. Selection uses the actual projected payload. -/
structure Agreement (base : Rows 10) : Prop where
  tests : ∀ x, d.Fits x → ∀ c, Ready base x c → d.bits x c
  vertex : ∀ x, d.Fits x → ∀ c, Ready base x c → ∀ i, c.Uncolored i →
    ∀ (m : Item), x.inner[i-1]? = some (m.key,m.payload) →
    ∀ v : Projection, v.Stored base m.payload →
    d.allowed v.bound ∧ ∃ cert : PointCertificate S T H,
      d.decode v.bound = .selected cert ∧ cert.origin = (d.read m.key).p

variable {d} {base : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

theorem Fits.gap (fit : d.Fits x) (bits : d.bits x c) (none : ∀ i, ¬c.Uncolored i) :
    Nonempty (SlabWitness S T H (d.left x).toRight (d.right x).toLeft) := by
  apply SiteEnd.covered_gap _ _ fit.order
  intro v range
  have hv := fit.rows.complete _ v.ray.vertex range
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hv
  have geom : (d.read (x.inner.map Prod.fst)[i]).p = v.p := eq ▸ fit.rows.lookup v.ray.vertex range
  obtain ⟨sl,sr⟩ := (d.read (x.inner.map Prod.fst)[i]).ray.directions_congr v.ray geom
  have no := mt (SiteEnd.Bits.uncolored bits i hi).mpr (none (i+1))
  simp only [siteRed,siteBlue,rightShadowTest,leftShadowTest,sl,sr,geom] at no ⊢
  exact Classical.byContradiction fun bad => no (not_or.mp bad)

theorem separate (a b : End) (v : SiteInput S) (w : PointCertificate S T H)
    (range : v.p.1 ∈ Icc a.point.1 b.point.1) (eq : w.origin = v.p)
    (free : ¬siteRed a.redExit v ∧ ¬siteBlue b.blueExit v) :
    a.Ordered (.selected w) ∧ (SiteEnd.selected w).Ordered b := by
  obtain ⟨sl,sr⟩ := v.ray.directions_congr w.rays eq.symm
  have mid := a.pivot_interior b v range free.1 free.2
  refine ⟨⟨by simpa only [SiteEnd.point,eq] using mid.1,?_⟩,
    by simpa only [SiteEnd.point,eq] using mid.2,?_⟩
  · cases a with
    | equality => trivial
    | selected p =>
      apply lt_of_not_ge
      intro le
      refine free.1 ⟨p.right,rfl,?_⟩
      simpa only [rightShadowTest,sl,←eq] using (rightTest_iff p w).mpr le
  cases b with
  | equality => trivial
  | selected p =>
    apply lt_of_not_ge
    intro le
    refine free.2 ⟨p.left,rfl,?_⟩
    simpa only [leftShadowTest,sr,←eq] using (leftTest_iff w p).mpr le

end Atlas

end DCH.Unified.Merger.SiteWorklist

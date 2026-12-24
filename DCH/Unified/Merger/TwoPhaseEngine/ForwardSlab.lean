module
public import DCH.Unified.Merger.TwoPhaseEngine.FusedTurns
public import DCH.Unified.Merger.TwoPhaseEngine.StackOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second
open Set ArchiveWindow
variable {S T U : Finset Point} {H : Finset Shortcut} {l r : ℝ}

/-- Geometric interpretation of a stack before fusing. A stationary
entry carries its actual free-rank trace. A reverse fragment can have a
temporary cut at either end, including at the edge of the repair. -/
inductive Fragments (W : EdgeWindows S U) :
    ℝ → ℝ → List (SiteBand S T H) → List (PhaseEvent S T H) → ℕ → Prop
  | nil (x : ℝ) : Fragments W x x [] [] 0
  | normal {r : ℝ} {p q : SiteEnd S T H} {s cells es rest log n}
      (trace : CellTrace W p q s cells es) (width : p.point.1 ≤ q.point.1)
      (tail : Fragments W q.point.1 r rest log n) :
      Fragments W p.point.1 r (CellTrace.bands cells ++ rest) (es ++ log) (n+1)
  | reverse {r : ℝ} (a b : ReverseEnd S T H) {rest log n}
      (sound : (SiteBand.reversed a b).Sound U) (width : a.column < b.column)
      (tail : Fragments W b.column r rest log n) :
      Fragments W a.column r (.reversed a b::rest) log (n+1)

variable {W : EdgeWindows S U} {raw : List (SiteBand S T H)} {es : List (PhaseEvent S T H)} {n : ℕ}

theorem Fragments.span (f : Fragments W l r raw es n) : l ≤ r := by
  induction f with
  | nil => exact le_rfl
  | normal _ width _ ih => exact width.trans ih
  | reverse _ _ _ width _ ih => exact width.le.trans ih

theorem Fragments.tiling (f : Fragments W l r raw es n) (g : RoofSite S T U H l r) :
    SiteBand.Tiling U l r raw := by
  induction f with
  | nil => exact .nil _
  | normal trace w tail ih =>
    exact (trace.stack_tiling (g.restrict le_rfl tail.span)).append (ih (g.restrict w le_rfl))
  | reverse a b sound w _ ih =>
    exact .cons _ sound w (ih (g.restrict w.le le_rfl))

private theorem bound {p q : SiteEnd S T H} {s cells}
    (trace : CellTrace W p q s cells es) : cells.length ≤ 1+2*es.length := by
  induction trace <;> simp only [List.length_cons,List.length_nil,List.length_append] <;> omega

theorem Fragments.size (f : Fragments W l r raw es n) : raw.length ≤ n+2*es.length := by
  induction f with
  | nil => simp
  | normal trace _ _ ih =>
    have := bound trace
    simp only [List.length_append,CellTrace.bands,List.length_map]
    omega
  | reverse _ _ _ _ _ ih => rw [List.length_cons];omega

structure Repaired (raw : List (SiteBand S T H)) where
  U : Finset Point
  lo : ℝ
  hi : ℝ
  geometry : Geometry S T U H lo hi
  windows : EdgeWindows S U
  events : List (PhaseEvent S T H)
  count : ℕ
  fragments : Fragments windows lo hi raw events count

theorem Repaired.tiling (d : Repaired raw) : SiteBand.Tiling d.U d.lo d.hi raw :=
  d.fragments.tiling d.geometry.roofSite

theorem Repaired.turns (d : Repaired raw) : Turns (interiorBands raw) :=
  d.geometry.turns d.tiling

def Repaired.Complete (d : Repaired raw) :=
  SiteBand.Tiling d.U d.lo d.hi (SiteBand.fuse raw) ∧
  raw.length ≤ d.count + 2*d.events.length ∧
  ∀ p : Point, d.lo < d.hi → p.1 ∈ Icc d.lo d.hi →
    ((∃ e ∈ (SiteBand.fuse raw).flatMap SiteBand.handles, e.point = p) ↔
      p ∈ upperHull S ∧ p ∈ upperHull T)

theorem Repaired.complete (d : Repaired raw) : d.Complete :=
  ⟨(SiteBand.fuse_correct d.tiling d.geometry.roofSite).tiling,d.fragments.size,
    fun _ width m => d.geometry.crossings d.tiling width m⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine

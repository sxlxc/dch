module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Exit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
namespace Scan

variable {z : SiteData} {back : Bool} {d : Line} {a : Loc} {b : Option Loc}
    {t : Params} {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}

def side (d : Line) (v : Loc) := strictlyAbove v.point (rayLine d)

theorem side_iff (sign : CorrectSign t d a) :
    side d a = true ↔ 0 < orientReal (d.a.eval t) (d.b.eval t) (a.eval t) := by
  unfold CorrectSign at sign
  unfold side strictlyAbove rayLine
  dsimp only
  cases e : decidePred polyOrient ![d.a.point,d.b.point,a.point] <;>
    rw [e] at sign <;> simp [Perturb.HasSign] at sign ⊢ <;> linarith

/-- Local conditions on the opposing edge, shortcut or extreme wall.
They mention no precomputed exit point or intersection coordinates. -/
def Bracket (t : Params) (back : Bool) (d : Line) (a : Loc) (b : Option Loc)
    (c : PointCertificate S T G) :=
  let front := frontier (clippedRegion (upperClosure T) G)
  CorrectSign t d a ∧ match b with
  | none => side d a = true ∧ ahead back c.origin (a.eval t) ∧
      ∀ y ≤ (a.eval t).2, ((a.eval t).1,y) ∈ front
  | some v => CorrectSign t d v ∧ side d a ≠ side d v ∧
      ∀ w ∈ Set.Icc (0:ℝ) 1, let p := segmentAt (a.eval t) (v.eval t) w
        p ∈ front ∧ (orientReal (d.a.eval t) (d.b.eval t) p = 0 → ahead back c.origin p)

theorem Bracket.geometry (br : Bracket t back d a b c)
    (edge : Adjacent (upperVertices S) (d.a.eval t) (d.b.eval t))
    (origin : (endpoint back d.a d.b).eval t = c.origin)
    (vertex : (boundary z back).vertex.eval t = c.origin) : Geometry t z back d a b c := by
  refine ⟨edge,vertex,origin,?_⟩
  obtain ⟨sa,h⟩ := br
  cases b with
  | none =>
    obtain ⟨pos,dir,wall⟩ := h
    have above := (side_iff sa).mp pos
    let p := d.a.eval t
    let q := d.b.eval t
    let u := a.eval t
    let y := lineYAt p q u.1
    have dx : 0 < q.1 - p.1 := sub_pos.mpr edge.2.2.1
    have le : y ≤ u.2 := by
      change 0 < orientReal p q u at above
      unfold orientReal at above
      unfold y lineYAt
      rw [← le_sub_iff_add_le',
        div_le_iff₀ dx]
      nlinarith
    have zero : orientReal p q (u.1,y) = 0 := by
      simp only [orientReal,y,lineYAt]
      field_simp
      ring
    have hit := exit_unique (x:=(u.1,y)) edge origin dir zero (wall y le)
    have eq := congrArg Prod.fst hit.symm
    exact eq
  | some v =>
    obtain ⟨sv,ne,front⟩ := h
    have signs := side_iff sa
    have other := side_iff sv
    let test := orientReal (d.a.eval t) (d.b.eval t)
    have cross : (0 < test (a.eval t) ∧ test (v.eval t) ≤ 0) ∨
        (test (a.eval t) ≤ 0 ∧ 0 < test (v.eval t)) := by unfold test;grind
    obtain ⟨w,mem,zero⟩ := straddle cross
    obtain ⟨on,dir⟩ := front w mem
    have hit := exit_unique edge origin (dir zero) zero on
    rw [← hit]
    refine ⟨?_,by unfold test at cross;rcases cross with h|h <;> linarith⟩
    simp only [orientReal,segmentAt]
    ring

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase

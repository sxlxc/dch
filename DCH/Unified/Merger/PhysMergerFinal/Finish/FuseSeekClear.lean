module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekFacts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekRaw
import Mathlib.Tactic

/-! An ordinary supporting edge at the observed exit excludes every incumbent shortcut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

namespace ProbeFacts
theorem clear (a : ProbeFacts x A τ d)
    (adj : Adjacent (upperVertices (A.side d).toFinset) (l.eval τ) (r.eval τ))
    (hit : pt.2 = edgeHeight (l.eval τ) (r.eval τ) pt.1)
    (inner : pt ∈ upperClosure (A.side (!d)).toFinset)
    (off : pt ∉ (A.side d).toFinset) :
    ∀ w ∈ x.family τ d, pt.1 ∉ w.extent (upperClosure (A.side d).toFinset) := by
  intro w mw cover
  rcases (a.cert.directions d).strictLocal w mw _ inner cover with low|⟨eq,m⟩|⟨eq,m⟩
  · exact low.not_ge ((upperEdge_support adj (pt.1,w.height pt.1) cover).trans_eq hit.symm)
  · exact off (eq.symm ▸ m)
  exact off (eq.symm ▸ m)

theorem exclusive (a : ProbeFacts x A τ d) (ml : l ∈ x.lane d) (mr : r ∈ x.lane d)
    (adj : Adjacent (upperVertices (A.side d).toFinset) (l.eval τ) (r.eval τ))
    (edge : Adjacent (upperVertices (A.side (!d)).toFinset) (ray.a.eval τ) (ray.b.eval τ))
    (touch : pt.2 = edgeHeight (ray.a.eval τ) (ray.b.eval τ) pt.1)
    (hit : pt.2 = edgeHeight (l.eval τ) (r.eval τ) pt.1)
    (clip : pt ∈ clippedRegion (upperClosure (A.side d).toFinset) (x.family τ d)) :
    ∀ w ∈ x.family τ d, pt.1 ∉ w.extent (upperClosure (A.side d).toFinset) := by
  intro w mw cover
  have meet := le_antisymm (hit.symm.le.trans ((mem_clippedRegion.mp clip).2 w mw))
      (upperEdge_support adj (pt.1,w.height pt.1) cover)
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mw)
  have lt := (a.cert.directions d).valid _ mc
  have eq : w = ⟨c.left.eval τ,c.right.eval τ,lt⟩ :=
    Option.some.inj (ev.symm.trans (SymShortcut.evalOption_eq_some rfl rfl))
  obtain ⟨u,mu,high⟩ := ((a.cert.directions d).active _ mw).1
  rw [eq] at meet high
  have same := a.separate _ mc _ ml _ mr _ (List.mem_toFinset.mp (upperVertices_subset _ edge.1))
    _ (List.mem_toFinset.mp (upperVertices_subset _ edge.2.1)) adj.2.2.1 edge.2.2.1
    pt.1 meet (hit.symm.trans touch) u.1
  exact high.not_ge ((upperEdge_support adj _ mu.1).trans_eq same)
end ProbeFacts

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek

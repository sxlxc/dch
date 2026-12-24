module
public import DCH.Unified.Merger.TwoPhaseEngine.WingBracket
public import DCH.Unified.Merger.SpineCore.ChordFace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay SymbolicApply Set SpineCore DisjointCoreCreate.Bridge
namespace Wing
variable {x : Data} {d east : Bool} {J : Inputs} {τ : Params} {r : ℕ}
  {base g h : Heap} {tab : IncidentTable} {a b : Point} {p q : Loc} {c : Cut}
local notation "U" => List.toFinset (Inputs.side J d)
local notation "F" => Data.family x τ d

/-- When a defining tip has disappeared, a clipped vertex can lie inside an edge.
Here both tips are required to be present. -/
theorem clipped_vertex (graph : Graph x r base) (dir : Direction τ J x d) (legal : J.Legal)
    (chords : Chords x d)
    (m : a ∈ ClippedChain U F) : a ∈ upperVertices U := by
  rw [clippedChain_of_vertex_cuts _ dir.apart] at m
  · exact m.1
  intro k mk
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  exact (cut_vertices graph dir legal chords mc ev).2.2

theorem edge_cases (graph : Graph x r base) (dir : Direction τ J x d) (legal : J.Legal)
    (chords : Chords x d)
    (edge : Adjacent (ClippedChain U F) a b) :
    Adjacent (upperVertices U) a b ∨
    ∃ c ∈ x.cuts d, c.left.eval τ = a ∧ c.right.eval τ = b := by
  have va := clipped_vertex graph dir legal chords edge.1
  have vb := clipped_vertex graph dir legal chords edge.2.1
  by_cases clear : ∀ p ∈ upperVertices U, a.1 < p.1 → b.1 ≤ p.1
  · exact .inl ⟨va,vb,edge.2.2.1,clear⟩
  push Not at clear
  obtain ⟨u,mu,au,ub⟩ := clear
  have gone : ¬ ∀ k ∈ F, u.2 ≤ k.height u.1 := by
    intro le
    exact ub.not_ge (edge.2.2.2 _ (SourceFace.real_mem mu le) au)
  push Not at gone
  obtain ⟨k,mk,lt⟩ := gone
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  obtain ⟨l,r,vl,vr⟩ := cut_vertices graph dir legal chords mc ev
  have tip {z : Point} (vz : z ∈ upperVertices U) (onCut : k.height z.1 = z.2) :
      z ∈ ClippedChain U F := by
    have survives : z.1 ∈ k.extent (clippedRegion (upperClosure U) F) := by
      rw [k.extent_survives mk dir.apart]
      change (z.1,k.height z.1) ∈ upperClosure U
      rw [onCut]
      exact vz.1
    change (z.1,k.height z.1) ∈ clippedRegion (upperClosure U) F at survives
    rw [onCut] at survives
    exact SourceFace.real_mem vz (mem_clippedRegion.mp survives).2
  have ml := tip vl (by simp [Shortcut.height])
  have mr := tip vr (by
    simp [Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')])
  obtain ⟨lu,ur⟩ := (strict_iff_inside vl vr mu).mp lt
  have low : k.left.1 ≤ a.1 := le_of_not_gt fun h =>
    ub.not_ge ((edge.2.2.2 _ ml h).trans lu.le)
  have high : b.1 ≤ k.right.1 := edge.2.2.2 _ mr (au.trans ur)
  have al : a.1 ≤ k.left.1 := le_of_not_gt fun h =>
    ((strict_iff_inside vl vr va).mpr ⟨h,au.trans ur⟩).not_ge
      ((mem_clippedRegion.mp edge.1.1).2 k mk)
  have rb : k.right.1 ≤ b.1 := le_of_not_gt fun h =>
    ((strict_iff_inside vl vr vb).mpr ⟨lu.trans ub,h⟩).not_ge
      ((mem_clippedRegion.mp edge.2.1.1).2 k mk)
  exact .inr ⟨c,mc,l.symm.trans (upperVertex_x_injective vl va (low.antisymm al)),
    r.symm.trans (upperVertex_x_injective vr vb (rb.antisymm high))⟩

theorem no_link (graph : Graph x r base) (dir : Direction τ J x d)
    (mp : p ∈ x.lane d) (survives : p.eval τ ∈ ClippedChain U F) : p.shortcut = none := by
  cases e : p.shortcut with
  | none => rfl
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (graph.shortcut p (inAll mp) i e)
    rw [lane_side graph mp] at mc
    obtain ⟨k,ev,lt⟩ := (dir.owners _ mp c mc).mp e
    exact (lt.not_ge ((mem_clippedRegion.mp survives.1).2 k
      (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,ev⟩)))).elim

end Wing

end DCH.Unified.Merger.TwoPhaseEngine

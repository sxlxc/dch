module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.ScanPayload
import Mathlib.Tactic

/-! Read the outgoing edge label alongside the interpolation at
a vertical alignment. This uses the very same rank as the split, even
at the last vertex where the edge is a singleton. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {L M : List Point} {α β : Type}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "Event" => PhaseEvent S T H
local notation "W" => sharpWindows S U

namespace EdgeTape

/-- Constant work after obtaining the alignment rank. -/
def aligned (t : EdgeTape L α) (s : ColumnArray L) (x : ℝ) : Option α :=
  let i := s.index x-1
  if h : i<L.length then some (t.atEdge i h) else none

theorem aligned_at (t : EdgeTape L α) (s : ColumnArray L)
    (sorted : L.Pairwise (fun p q => p.1<q.1)) {q : Point}
    (valid : s.Valid q.1) (span : Spans L q.1) (height : q.2=roof L q.1) :
    ∃a,t.aligned s q.1=some a ∧ t.At q a := by
  let j := s.index q.1
  have hn : j≤L.length := by
    have h := (s.index_bounds q.1).2.trans s.keys.bounded
    simpa [j,s.keys_eq] using h
  obtain ⟨⟨a,ha,below⟩,⟨b,hb,above⟩⟩ := span
  obtain ⟨ia,hia,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib,hib,rfl⟩ := List.mem_iff_getElem.mp hb
  have pos : 0<j := lt_of_le_of_lt (Nat.zero_le ia) ((s.before_after valid ia hia).mp below)
  have prev : j-1<L.length := by omega
  have hl := (s.before_after valid (j-1) prev).mpr (by change j-1<j; omega)
  have hr : q.1≤(edgeAt L (j-1) prev).r.1 := by
    dsimp only [edgeAt]
    by_cases h : j<L.length
    · simp only [show min (j-1+1) (L.length-1)=j by omega]
      exact (lt_of_not_ge fun h' => (lt_irrefl j) ((s.before_after valid j h).mp h')).le
    · simp only [show min (j-1+1) (L.length-1)=j-1 by omega]
      rcases (show ib≤j-1 by omega).lt_or_eq with lt|eq
      · exact above.trans (List.pairwise_iff_getElem.mp sorted _ _ hib prev lt).le
      · simpa [eq] using above
  refine ⟨_,?_,j-1,prev,⟨⟨hl,hr⟩,?_⟩,rfl⟩
  · simp only [aligned,show s.index q.1=j from rfl,prev,↓reduceDIte]
  · let e := edgeAt L (j-1) prev
    have edge : e∈edges L := by unfold e; rw [←edges_get]; exact List.getElem_mem _
    have on := (graph_roof sorted (q.1,edgeHeight e.l e.r q.1)).mp ⟨e,edge,⟨hl,hr⟩,rfl⟩
    exact height.trans on.2.symm

end EdgeTape
end DCH.Merger

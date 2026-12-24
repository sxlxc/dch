module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.DirectWindows
import Mathlib.Tactic

/-! The splitter slice supplies the sharp range of the stationary
chain. This includes a missing first or last endpoint and an empty
slice. Recovering the first incident edge needs one comparison and a
saturating predecessor, with no rank search. -/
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

open OracleArray

variable {tab : CandidateTable S} {p q : Point} {s : Slice (SiteInput S)}

namespace CandidateFrame

def incoming (first n : ℕ) := if first=n then first else first-1

theorem incoming_rank (frame : CandidateFrame tab p q s) (rows : SliceRows p q s)
    (ord : p.1≤q.1) (i : ℕ) (hi : i<(UpperChain S).length) :
    i < incoming s.first (UpperChain S).length ↔ (edgeAt A i hi).r.1<p.1 := by
  let j := min (i+1) ((UpperChain S).length-1)
  have hj : j<(UpperChain S).length := by unfold j;omega
  have size : s.first≤(UpperChain S).length := tab.size ▸ frame.backing ▸ s.order.trans s.bound
  have next : i < incoming s.first (UpperChain S).length ↔ j<s.first := by
    unfold incoming j
    split <;> omega
  rw [next]
  constructor
  · exact frame.earlier j hj
  · intro lt
    change A[j].1<p.1 at lt
    by_contra! h
    rcases lt_or_ge j s.past with k|k
    · exact lt.not_ge (frame.between rows j h k).choose_spec.1
    · exact lt.not_ge (ord.trans (frame.later j hj k).le)

def aligned (frame : CandidateFrame tab p q s) (rows : SliceRows p q s)
    (ord : p.1≤q.1) (store : ColumnArray A) (valid : ∀x,store.Valid x) :
    AlignedArray A p.1 q.1 := by
  have bound : s.past≤(UpperChain S).length := tab.size ▸ frame.backing ▸ s.bound
  have rank := frame.past_rank rows ord store (valid _)
  refine ⟨store,⟨incoming s.first (UpperChain S).length,s.past,⟨?_,bound⟩,
    frame.incoming_rank rows ord,?_⟩,ord,fun x _ => valid x⟩
  · have := s.order
    unfold incoming
    split <;>omega
  · intro i hi
    rw [rank]
    exact (store.before_after (valid _) i hi).symm

end CandidateFrame

end DCH.Merger

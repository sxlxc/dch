module

public import DCH.IntervalTree.EnvelopeChunks
public import DCH.IntervalTree.Route
import Mathlib.Tactic

/-! The chunk intervals produced from a block have disjoint interiors.
This supplies the width and ordering hypotheses in the secondary-size
argument from the actual vertices and their two boundary slopes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree

theorem label_adjacent (previous : Option Point) (cs : List (List Point)) (nz : ∀ c ∈ cs, c ≠ []) :
    (labelChunks previous cs).IsChain (fun c d => c.lo = d.hi) := by
  induction cs generalizing previous with
  | nil => simp [labelChunks]
  | cons c cs ih =>
    cases c with
    | nil => exact (nz _ List.mem_cons_self rfl).elim
    | cons p ps =>
      have tail := ih (some ((p::ps).getLastD p)) (fun c hc => nz c (List.mem_cons_of_mem _ hc))
      cases cs with
      | nil => simp [labelChunks]
      | cons d ds =>
        cases d with
        | nil => exact (nz _ (by simp) rfl).elim
        | cons q qs =>
          apply List.isChain_cons_cons.mpr ⟨?_,tail⟩
          simp [lowerEnd,upperEnd]

theorem intervals_ordered (xs : List EnvelopeChunk) (ok : ∀ c ∈ xs, c.lo ≤ c.hi)
    (touch : xs.IsChain (fun a b => a.lo = b.hi)) : xs.Pairwise (fun a b => b.hi ≤ a.lo) := by
  match xs with
  | [] | [_] => simp
  | a::b::rest =>
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp touch
    have sub := intervals_ordered (b::rest) (fun z hz => ok z (List.mem_cons_of_mem _ hz)) tail
    apply List.pairwise_cons.mpr ⟨?_,sub⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hr
    · exact edge.ge
    · exact ((List.pairwise_cons.mp sub).1 z hr).trans ((ok b (by simp)).trans edge.ge)

def EnvelopeChunk.asChunk (c : EnvelopeChunk) : Chunk :=
  ⟨⟨min c.lo c.hi,c.hi,min_le_right ..⟩,c.lines.toFinset⟩

def blockChunks (S : Finset Point) (h : ℕ) : List Chunk :=
  ((labelChunks none (((UpperChain S).foldl (Chunks.push h) Chunks.empty).finish)).map
    EnvelopeChunk.asChunk).reverse

/-- Reversing the primal chunk list gives the envelope's coordinate order.
The computed positive-width chunks have at most 2h−1 line records. -/
theorem blockChunks_valid (S : Finset Point) (h : ℕ) (pos : 0 < h) :
    (blockChunks S h).Pairwise Before ∧ ∀ c ∈ blockChunks S h,
      c.range.lo < c.range.hi ∧ c.lines.card < 2*h ∧
      ∀ x : ℝ, x ∈ c.range.points ↔ ∃ p ∈ c.lines, x ∈ Envelope.activity S p := by
  let cs := ((UpperChain S).foldl (Chunks.push h) Chunks.empty).finish
  let out := labelChunks none cs
  have packed := packed_envelope S h pos
  change _ ∧ ∀ c ∈ out, _ at packed
  have widths : ∀ c ∈ out, c.lo ≤ c.hi := fun c hc => (packed.2 c hc).1.1.le
  have chunks := Chunks.pack h pos (UpperChain S)
  have adj := label_adjacent none cs (fun c hc => List.ne_nil_of_length_pos (chunks.2.1 c hc).1)
  have order := intervals_ordered _ widths adj
  constructor
  · change (out.map EnvelopeChunk.asChunk).reverse.Pairwise Before
    rw [List.pairwise_reverse,List.pairwise_map]
    apply order.imp_of_mem
    intro a b ha _ hab
    change b.hi ≤ min a.lo a.hi
    simpa [min_eq_left (widths a ha)] using hab
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    have valid := (packed.2 _ hz).1
    have sorted : min z.lo z.hi = z.lo := min_eq_left valid.1.le
    refine ⟨by simpa [EnvelopeChunk.asChunk,sorted] using valid.1,
      (List.toFinset_card_le _).trans_lt (packed.2 _ hz).2.1,?_⟩
    intro x
    simpa [EnvelopeChunk.asChunk,Range.points,sorted] using (valid.2 x).symm

end DCH.IntervalTree

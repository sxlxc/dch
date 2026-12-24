module

public import DCH.IntervalTree.ChunkRange
import Mathlib.Tactic

/-! Label the chunks returned by the streaming packer with the crossings
of their two boundary pairs. Unbounded ends have no defining line.
A short sole chunk has the whole real line as its span. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Envelope

structure EnvelopeChunk where
  lines : List Point
  lo : EReal
  hi : EReal

/-- Only one predecessor is needed while enumerating chunk ends. The
first record of the next chunk supplies the right-hand primal neighbor. -/
def labelChunks (previous : Option Point) : List (List Point) → List EnvelopeChunk
  | [] => []
  | []::cs => labelChunks previous cs
  | (p::ps)::cs =>
    let last := (p::ps).getLastD p
    let next := cs.head?.bind List.head?
    ⟨p::ps,lowerEnd last next,upperEnd p previous⟩ :: labelChunks (some last) cs

def CorrectChunk (S : Finset Point) (c : EnvelopeChunk) := c.lo < c.hi ∧
  ∀ x : ℝ, (∃ p ∈ c.lines, x ∈ activity S p) ↔ c.lo ≤ x ∧ (x : EReal) ≤ c.hi

private theorem chunk_positive {S : Finset Point} {p : Point} {cs : List Point}
    (mem : p ∈ upperVertices S) (lo hi : EReal)
    (cover : ∀ x : ℝ, (∃ q ∈ p::cs, x ∈ activity S q) ↔ lo ≤ x ∧ (x : EReal) ≤ hi) : lo < hi := by
  obtain ⟨a,b,hab,strict⟩ := upperVertex_exposed_interval mem
  obtain ⟨u,au,ub⟩ := exists_between hab
  obtain ⟨v,uv,vb⟩ := exists_between ub
  have within (y : ℝ) (ay : a < y) (yb : y < b) : lo ≤ y ∧ (y : EReal) ≤ hi := by
    apply (cover y).mp
    refine ⟨p,List.mem_cons_self,fun r hr => ?_⟩
    rcases eq_or_ne r p with rfl|ne
    · rfl
    · exact (strict y ⟨ay,yb⟩ r hr ne).le
  exact ((within u au ub).1.trans_lt (EReal.coe_lt_coe_iff.mpr uv)).trans_le (within v (au.trans uv) vb).2

private theorem first_flatten (cs : List (List Point)) (nonempty : ∀ s ∈ cs, s ≠ []) :
    cs.flatten.head? = cs.head?.bind List.head? := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases c with
    | nil => exact (nonempty [] List.mem_cons_self rfl).elim
    | cons => rfl

theorem label_correct {S : Finset Point} (pre : List Point) (cs : List (List Point))
    (eq : UpperChain S = pre++cs.flatten) (nonempty : ∀ c ∈ cs, c ≠ []) :
    (labelChunks pre.getLast? cs).map EnvelopeChunk.lines = cs ∧
      ∀ c ∈ labelChunks pre.getLast? cs, CorrectChunk S c := by
  induction cs generalizing pre with
  | nil => simp [labelChunks]
  | cons c cs ih =>
    cases c with
    | nil => exact (nonempty [] List.mem_cons_self rfl).elim
    | cons p ps =>
      let part := p::ps
      let last := part.getLastD p
      have nz : ∀ a ∈ cs, a ≠ [] := fun a ha => nonempty a (List.mem_cons_of_mem _ ha)
      have next : (pre++part).getLast? = some last := by
        simp [part,last,List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil p ps)]
      have tail := ih (pre++part) (by simpa [part,List.append_assoc] using eq) nz
      rw [next] at tail
      have eq' : UpperChain S = pre++p::(ps++cs.flatten) := by simpa using eq
      have semantic (x : ℝ) := chunk_endpoints pre p ps cs.flatten eq' x
      have high : p ∈ upperVertices S := mem_upperChain.mp (eq' ▸ (by simp : p ∈ pre++p::(ps++cs.flatten)))
      simp only [first_flatten cs nz] at semantic
      have positive := chunk_positive high _ _ semantic
      exact ⟨congrArg (part :: ·) tail.1,fun e he => (List.mem_cons.mp he).elim
        (fun h => h ▸ And.intro positive semantic) (tail.2 e)⟩

/-- Builds the actual line lists and geometric intervals for a block.
The coincidence of consecutive endpoint values is included in the exact
closed-interval relation. -/
theorem packed_envelope (S : Finset Point) (h : ℕ) (pos : 0 < h) :
    let cs := ((UpperChain S).foldl (Chunks.push h) Chunks.empty).finish
    let out := labelChunks none cs
    (out.map EnvelopeChunk.lines).flatten = UpperChain S ∧
    ∀ c ∈ out, CorrectChunk S c ∧ c.lines.length < 2*h ∧ (h ≤ c.lines.length ∨ out.length = 1) := by
  dsimp only
  let cs := ((UpperChain S).foldl (Chunks.push h) Chunks.empty).finish
  have pack := Chunks.pack h pos (UpperChain S)
  change cs.flatten = _ ∧ (∀ c ∈ cs, _) ∧ (∀ c ∈ cs, _) ∧ _ at pack
  have spec := label_correct (S := S) [] cs (by simpa using pack.1.symm)
    (fun c hc => List.ne_nil_of_length_pos (pack.2.1 c hc).1)
  change (labelChunks none cs).map EnvelopeChunk.lines = cs ∧ _ at spec
  refine ⟨spec.1 ▸ pack.1,fun c hc => ?_⟩
  have mem : c.lines ∈ cs := spec.1 ▸ List.mem_map_of_mem hc
  have len := congrArg List.length spec.1
  simp only [List.length_map] at len
  exact ⟨spec.2 c hc,(pack.2.1 _ mem).2,(pack.2.2.1 _ mem).imp_right (fun eq => len.trans (congrArg List.length eq))⟩

end DCH.IntervalTree

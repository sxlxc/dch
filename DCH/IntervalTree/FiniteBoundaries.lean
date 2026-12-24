module

public import DCH.IntervalTree.Snapshot
public import DCH.IntervalTree.LocalSpan
public import DCH.Perturb.HistoricalKeys
import Mathlib.Tactic

/-! Every finite endpoint installed by a packed envelope is a crossing
of two input records in the defining block. With pair-separating keys
the same endpoint cannot come from two disjoint live blocks. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Merger Envelope
open scoped Classical

def IncidentKey (B : Finset Point) (x : ℝ) := ∃ l ∈ B, ∃ r ∈ B, l.1 < r.1 ∧ x = edgeSlope l r

theorem vertex_boundary {B : Finset Point} {A Z : List Point} {p : Point}
    (cut : UpperChain B = A++p::Z) (x : ℝ) :
    (lowerEnd p Z.head? = x → IncidentKey B x) ∧
    (upperEnd p A.getLast? = x → IncidentKey B x) := by
  have valid := vertex_links cut
  have left := valid.prev_ok
  have right := valid.next_ok
  constructor
  · cases e : Z.head? with
    | none => simp [lowerEnd]
    | some q =>
      change (match Z.head? with | some q => Adjacent (upperVertices B) p q | none => _) at right
      rw [e] at right
      intro eq
      exact ⟨p,upperVertices_subset _ right.1,q,upperVertices_subset _ right.2.1,right.2.2.1,
        (EReal.coe_eq_coe_iff.mp eq).symm⟩
  · cases e : A.getLast? with
    | none => simp [upperEnd]
    | some q =>
      change (match A.getLast? with | some q => Adjacent (upperVertices B) q p | none => _) at left
      rw [e] at left
      intro eq
      exact ⟨q,upperVertices_subset _ left.1,p,upperVertices_subset _ left.2.1,left.2.2.1,
        (EReal.coe_eq_coe_iff.mp eq).symm⟩

theorem labeled_boundary {B : Finset Point} (pre : List Point) (cs : List (List Point))
    (eq : UpperChain B = pre++cs.flatten) (nz : ∀ c ∈ cs, c ≠ []) (x : ℝ) (z : EnvelopeChunk)
    (hz : z ∈ labelChunks pre.getLast? cs) (endpoint : z.lo = x ∨ z.hi = x) : IncidentKey B x := by
  induction cs generalizing pre with
  | nil => simp [labelChunks] at hz
  | cons c cs ih =>
    cases c with
    | nil => exact (nz _ List.mem_cons_self rfl).elim
    | cons p ps =>
      let chunk := p::ps
      let last := chunk.getLastD p
      have tail : UpperChain B = (pre++chunk) ++ cs.flatten := by simpa [chunk] using eq
      have nz' : ∀ c ∈ cs, c ≠ [] := fun c hc => nz c (List.mem_cons_of_mem _ hc)
      have prev : (pre++chunk).getLast? = some last := by
        simp [last,chunk,List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil p ps)]
      rcases List.mem_cons.mp hz with rfl|mem
      · rcases endpoint with le|ri
        · have ends : cs.flatten.head? = cs.head?.bind List.head? := by
            cases cs with
            | nil => rfl
            | cons c cs =>
              cases c with
              | nil => exact (nz' _ List.mem_cons_self rfl).elim
              | cons => rfl
          have cut : chunk.dropLast ++ [last] = chunk := by
            simpa [last,List.getLast?_eq_some_getLast (show chunk ≠ [] from List.cons_ne_nil p ps)] using
              List.dropLast_append_getLast (show chunk ≠ [] from List.cons_ne_nil p ps)
          have linked : UpperChain B = (pre++chunk.dropLast)++last::cs.flatten := by
            rw [tail]
            simpa only [List.append_assoc,List.singleton_append] using
              congrArg (fun v => pre ++ v ++ cs.flatten) cut.symm
          apply (vertex_boundary linked x).1
          rw [ends]; exact le
        · exact (vertex_boundary (p := p) (Z := ps++cs.flatten) (A := pre) (by simpa using eq) x).2 ri
      · exact ih (pre++chunk) tail nz' (by rw [prev]; exact mem)

theorem block_endpoint (B : Finset Point) (h : ℕ) (pos : 0 < h) (c : Chunk)
    (member : c ∈ blockChunks B h) (x : ℝ) (edge : c.range.lo = x ∨ c.range.hi = x) : IncidentKey B x := by
  let cs := ((UpperChain B).foldl (Chunks.push h) Chunks.empty).finish
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
  have width := ((packed_envelope B h pos).2 z hz).1.1
  have pack := Chunks.pack h pos (UpperChain B)
  apply labeled_boundary (B := B) [] cs (by simpa using pack.1.symm)
    (fun c hc => List.ne_nil_of_length_pos (pack.2.1 _ hc).1) x z hz
  simpa [EnvelopeChunk.asChunk,min_eq_left width.le] using edge

def PairSeparated (S : Set Point) : Prop :=
  ∀ l ∈ S, ∀ r ∈ S, l.1 < r.1 → ∀ u ∈ S, ∀ v ∈ S, u.1 < v.1 →
    edgeSlope l r = edgeSlope u v → l = u ∧ r = v

/-- A finite key used on both block envelopes identifies both of its
incident records. Unrelated crossings at an equal unperturbed abscissa
are addressed by the simultaneous specialization below. -/
theorem shared_key_block {A B : Finset Point} {S : Set Point} (unique : PairSeparated S)
    (a : (↑A : Set Point) ⊆ S) (b : (↑B : Set Point) ⊆ S) (sep : Disjoint A B) (x : ℝ)
    (ax : IncidentKey A x) (bx : IncidentKey B x) : False := by
  obtain ⟨l,hl,r,hr,lr,ea⟩ := ax
  obtain ⟨u,hu,v,hv,uv,eb⟩ := bx
  have eq := (unique l (a hl) r (a hr) lr u (b hu) v (b hv) uv (ea.symm.trans eb)).1
  exact Finset.disjoint_left.mp sep hl (eq ▸ hu)

open Perturb Perturb.HistoricalKey Filter in
theorem lifted_pair_separation (S : Finset Point) (tag : Point → ℕ) (ht : Set.InjOn tag S) :
    ∀ᶠ η in PositiveLimit, PairSeparated (↑(S.image (lift (serialError tag) η)) : Set Point) := by
  classical
  let pairs := (S ×ˢ S).filter fun p => p.1.1 < p.2.1
  have incr (p : ↥pairs) : p.val.1.1 < p.val.2.1 :=
    (Finset.mem_filter.mp (p.property : p.val ∈ (S ×ˢ S).filter (fun a => a.1.1 < a.2.1))).2
  let E := pairs.attach.image (fun p => (⟨p.val.1,p.val.2,incr p⟩ : Edge))
  have enter {l r : Point} (hl : l ∈ S) (hr : r ∈ S) (lt : l.1 < r.1) :
      (⟨l,r,lt⟩ : Edge) ∈ E :=
    Finset.mem_image.mpr ⟨⟨(l,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl,hr⟩,lt⟩⟩,by simp,rfl⟩
  have records (e : Edge) (he : e ∈ E) : e.left ∈ S ∧ e.right ∈ S := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
  filter_upwards [eventually_distinct E ht records] with η unique
  intro l hl r hr
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
  intro ab u hu v hv
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
  intro cd eq
  have e : (⟨a,b,ab⟩ : Edge) = ⟨c,d,cd⟩ := unique (enter ha hb ab) (enter hc hd cd) eq
  obtain ⟨rfl,rfl⟩ : a = c ∧ b = d := ⟨congrArg Edge.left e,congrArg Edge.right e⟩
  exact ⟨rfl,rfl⟩

end DCH.IntervalTree

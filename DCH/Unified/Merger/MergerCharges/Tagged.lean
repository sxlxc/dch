module

public import DCH.Unified.Merger.MergerCharges.Symbolic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open MergerBands Update Filter PerturbCmp

def sourceAt (q : Query) (k : Bool × ℕ) : TaggedPoint :=
  if k.1 then (q.B.node k.2).point else (q.A.node k.2).point

private theorem tag_canonical {pool : Finset Point} {x : TaggedPoint}
    (m : x ∈ activePool pool) : ∀ b, x.tag = .boundary b → x.pt = (0,0) := by
  intro b eq
  simp only [activePool,Finset.mem_union,Finset.mem_image] at m
  rcases m with ((⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | ⟨_,_,rfl⟩) | ⟨_,_,rfl⟩ <;>
    first | rfl | contradiction

/-- Read a departure on the same symbolic chain that supplied its index.
The bounds on indices come from the executed walk itself. -/
theorem departure_source {q : Query} {pool : Finset Point} {s t}
    (ready : q.Ready pool s) {walk : ExecutedSearch}
    (a : q.A.MatchesAt t walk.A) (b : q.B.MatchesAt t walk.B)
    {k : Bool × ℕ} (m : k ∈ walk.result.departures) :
    sourceAt q k ∈ activePool pool ∧ (sourceAt q k).eval t = inputAt walk.A walk.B k := by
  have inside := walk.result_spec.2.initial _ m
  rcases k with ⟨g,i⟩
  cases g
  · have hi : i < q.A.length := by rw [← a.length_eq]; exact inside.2.trans_le walk.valid.2.2.1
    refine ⟨ready.ap i hi _ (by simp [SymbolicBridgeSearch.SymNeighbors.points,sourceAt]),?_⟩
    change _ = (walk.A.node i).point
    rw [a.node_eq i hi]
    rfl
  have hi : i < q.B.length := by rw [← b.length_eq]; exact inside.2.trans_le walk.valid.2.2.2.2.2
  refine ⟨ready.bp i hi _ (by simp [SymbolicBridgeSearch.SymNeighbors.points,sourceAt]),?_⟩
  change _ = (walk.B.node i).point
  rw [b.node_eq i hi]
  rfl

/-- Turn a per-position classification at the zero selection premium of
the abstract search into a physical account. No injectivity of coordinate
decoding is required. The corner set may include demotion exceptions. -/
theorem tagged_departures {I K : Inputs} {L : List Point} {e : Update.Edit} {q : Query}
    {pool corners : Finset Point} {s h v} {r : SearchResult}
    (ready : q.Ready pool s) (found : Found e q h v r)
    (realized : ∀ᶠ t in levels, ∃ walk : ExecutedSearch,
      q.A.MatchesAt t walk.A ∧ q.B.MatchesAt t walk.B ∧ q.z.denomNeZero t ∧
      walk.z = q.z.evalX t ∧ walk.jumps = q.jump ∧ walk.start = q.start)
    (classify : ∀ k ∈ r.departures, let x := sourceAt q k
      x ∈ activePool ∅ ∨ x.pt ∈ L ∨ x.pt ∈ corners ∨
        ∃ g, departureCredit I K g ∅ ∅ 0 x.pt)
    (old new : Finset Point) : SearchMatch I K L old new r corners.card := by
  obtain ⟨t,agree,walk,a,b,den,z,jump,start⟩ := ((search_agrees ready found).and realized).exists
  have same := agree walk a b den z jump start
  refine .inr ⟨walk,t,corners,same,le_rfl,?_⟩
  intro x m
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,eq⟩ := departure_source ready a b hk
  refine ⟨sourceAt q k,eq,tag_canonical mem,?_⟩
  rw [same] at hk
  exact (classify k hk).imp_right fun h₁ => h₁.imp_right fun h₂ =>
    h₂.imp_right fun ⟨g,fall⟩ => ⟨g,lift_zero fall old new⟩

end DCH.Unified.Merger.MergerCharges

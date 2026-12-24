module

public import DCH.Queries.Features
import Mathlib.Tactic

/-! Combine the contact candidates in constant many passes. The proof
covers the interior, both exterior tangents, the relative interior of a
maximal face, polygon vertices and the two endpoints of a segment. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open Set

def vertex (q a b : Point) : Answer :=
  if 0 < turn q a b then .vertex (.polygon a b) else .vertex (.endpoint a)

theorem vertex_ok {S : Finset Point} {q a b : Point} (hb : b ∈ S)
    (left : Contact (convexHull ℝ (S : Set Point)) q a true ⟨q,a⟩)
    (right : Contact (convexHull ℝ (S : Set Point)) q b false ⟨q,b⟩) :
    ValidAnswer S (.tangent q) (vertex q a b) := by
  unfold vertex
  split
  next pos => exact ⟨pos,left,right⟩
  next neg =>
    have km := subset_convexHull ℝ (S : Set Point) hb
    have eq := le_antisymm (le_of_not_gt neg) (left.2.2.1 b km)
    have mem : b ∈ segment ℝ q a := left.2.2.2 ▸ (show b ∈ convexHull ℝ (S : Set Point) ∩
      {x | turn q a x = 0} from ⟨km,eq⟩)
    obtain ⟨u,v,_,hv,sum,eb⟩ := mem
    have pos : 0 < v := lt_of_le_of_ne hv fun e => by
      rw [← e,add_zero] at sum
      rw [← e,sum,one_smul,zero_smul,add_zero] at eb
      exact right.1 eb
    have scale (z : Point) : turn q b z = v * turn q a z := by
      rw [← eb,show u = 1-v by linarith]
      dsimp [turn]
      ring
    refine ⟨left.1,Set.Subset.antisymm (fun z hz => ?_) (fun z hz => (left.2.2.2 ▸ hz :
      z ∈ convexHull ℝ (S : Set Point) ∩ {x | turn q a x = 0}).1)⟩
    have bounds : turn q b z ≤ 0 := right.2.2.1 _ hz
    rw [scale] at bounds
    have zero := (nonpos_of_mul_nonpos_right bounds pos).antisymm (left.2.2.1 _ hz)
    exact left.2.2.2 ▸ (show z ∈ convexHull ℝ (S : Set Point) ∩ {x | turn q a x = 0} from ⟨hz,zero⟩)

def outsidePair (cs : List Candidate) (q : Point) : Option Answer := do
  let l ← cs.findSome? (fun c => c.exterior q true)
  let r ← cs.findSome? (fun c => c.exterior q false)
  return .outside l r

def vertexPair (cs : List Candidate) (q : Point) : Option Answer := do
  let a ← cs.findSome? (fun c => c.incident q true)
  let b ← cs.findSome? (fun c => c.incident q false)
  return vertex q a b

def classify (cs : List Candidate) (q : Point) : Answer :=
  ((cs.findSome? (fun c => c.edge q)).map Answer.edge).getD
    ((outsidePair cs q).getD ((vertexPair cs q).getD .interior))

private theorem found {α β : Type*} {cs : List α} {f : α → Option β}
    (hit : ∃ c ∈ cs, ∃ p, f c = some p) : ∃ p, cs.findSome? f = some p := by
  cases e : cs.findSome? f with
  | some p => exact ⟨p,rfl⟩
  | none =>
    obtain ⟨c,hc,p,m⟩ := hit
    rw [(List.findSome?_eq_none_iff.mp e) c hc] at m
    contradiction

def Complete (cs : List Candidate) (S : Finset Point) (q : Point) : Prop :=
  ∀ a ∈ S, q ≠ a → ∀ d, OnSide S q a d →
    ∃ c ∈ cs, a ∈ segment ℝ c.face.a c.face.b ∧ c.side q a = d

private theorem outside_exists {S : Finset Point} {q : Point} {cs : List Candidate}
    (valid : ∀ c ∈ cs, c.Valid S q) (complete : Complete cs S q) (hn : S.Nonempty)
    (out : q ∉ convexHull ℝ (S : Set Point)) : ∃ ans, outsidePair cs q = some ans := by
  have one (d : Bool) : ∃ f, cs.findSome? (fun c => c.exterior q d) = some f := by
    obtain ⟨a,ha,ne,ray⟩ := exterior_ray hn out d
    obtain ⟨c,hc,mem,side⟩ := complete a ha ne d ray
    exact found ⟨c,hc,c.face,side ▸ (valid c hc).exterior_hit out mem⟩
  obtain ⟨l,hl⟩ := one true
  obtain ⟨r,hr⟩ := one false
  exact ⟨.outside l r,by simp [outsidePair,hl,hr]⟩

private theorem vertex_exists {S : Finset Point} {q : Point} {cs : List Candidate}
    (valid : ∀ c ∈ cs, c.Valid S q) (complete : Complete cs S q)
    (hn : (S.erase q).Nonempty) (inside : q ∈ convexHull ℝ (S : Set Point))
    (out : q ∉ convexHull ℝ (↑(S.erase q) : Set Point)) : ∃ ans, vertexPair cs q = some ans := by
  have one (d : Bool) : ∃ p, cs.findSome? (fun c => c.incident q d) = some p := by
    obtain ⟨a,ha,ne,ray⟩ := exterior_ray hn out d
    have whole : OnSide S q a d := by
      intro z hz
      by_cases eq : z = q
      · cases d <;> simp [eq,turn]
      · exact ray z (Finset.mem_erase.mpr ⟨eq,hz⟩)
    obtain ⟨c,hc,mem,side⟩ := complete a (Finset.mem_erase.mp ha).2 ne d whole
    obtain ⟨p,hp⟩ := (valid c hc).incident_hit inside out mem ne
    exact found ⟨c,hc,p,side ▸ hp⟩
  obtain ⟨a,ha⟩ := one true
  obtain ⟨b,hb⟩ := one false
  exact ⟨vertex q a b,by simp [vertexPair,ha,hb]⟩

private theorem outside_ok {S : Finset Point} {q : Point} {cs : List Candidate}
    (valid : ∀ c ∈ cs, c.Valid S q) {ans} (hit : outsidePair cs q = some ans) :
    ValidAnswer S (.tangent q) ans := by
  cases l : cs.findSome? (fun c => c.exterior q true) with
  | none => simp [outsidePair,l] at hit
  | some a =>
    cases r : cs.findSome? (fun c => c.exterior q false) with
    | none => simp [outsidePair,l,r] at hit
    | some b =>
      obtain ⟨u,hu,h1⟩ := List.exists_of_findSome?_eq_some l
      obtain ⟨v,hv,h2⟩ := List.exists_of_findSome?_eq_some r
      have ld := (valid u hu).exterior_ok h1
      have rd := (valid v hv).exterior_ok h2
      obtain rfl : Answer.outside a b = ans := by simpa [outsidePair,l,r] using hit
      exact ⟨ld.1,ld.2,rd.2⟩

private theorem pair_ok {S : Finset Point} {q : Point} {cs : List Candidate}
    (valid : ∀ c ∈ cs, c.Valid S q) {ans} (hit : vertexPair cs q = some ans) :
    ValidAnswer S (.tangent q) ans := by
  cases l : cs.findSome? (fun c => c.incident q true) with
  | none => simp [vertexPair,l] at hit
  | some a =>
    cases r : cs.findSome? (fun c => c.incident q false) with
    | none => simp [vertexPair,l,r] at hit
    | some b =>
      obtain ⟨u,hu,h1⟩ := List.exists_of_findSome?_eq_some l
      obtain ⟨v,hv,h2⟩ := List.exists_of_findSome?_eq_some r
      have ld := (valid u hu).incident_ok h1
      have rd := (valid v hv).incident_ok h2
      obtain rfl : vertex q a b = ans := by simpa [vertexPair,l,r] using hit
      exact vertex_ok rd.1 ld.2 rd.2

theorem classify_correct {S : Finset Point} {cs : List Candidate} {q : Point}
    (valid : ∀ c ∈ cs, c.Valid S q) (complete : Complete cs S q) (hn : (S.erase q).Nonempty) :
    ValidAnswer S (.tangent q) (classify cs q) := by
  unfold classify
  cases e : cs.findSome? (fun c => c.edge q) with
  | some f =>
    obtain ⟨c,hc,hit⟩ := List.exists_of_findSome?_eq_some e
    exact (valid c hc).edge_ok hit
  | none =>
    cases out : outsidePair cs q with
    | some a => exact outside_ok valid out
    | none =>
      cases v : vertexPair cs q with
      | some a => exact pair_ok valid v
      | none =>
        change q ∈ interior (convexHull ℝ (S : Set Point))
        by_contra bd
        by_cases inside : q ∈ convexHull ℝ (S : Set Point)
        · by_cases removed : q ∈ convexHull ℝ (↑(S.erase q) : Set Point)
          · obtain ⟨a,ha,ne,d,ray⟩ := boundary_ray removed bd
            obtain ⟨c,hc,_,_⟩ := complete a ha ne d ray
            have strict := (valid c hc).strict_between removed
            have hit := List.findSome?_eq_none_iff.mp e c hc
            simp [Candidate.edge,strict] at hit
          · obtain ⟨a,hit⟩ := vertex_exists valid complete hn inside removed
            rw [v] at hit
            contradiction
        · obtain ⟨a,hit⟩ := outside_exists valid complete (hn.mono (Finset.erase_subset ..)) inside
          rw [out] at hit
          contradiction

end DCH.Primal

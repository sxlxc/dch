module

public import DCH.Merger.Boundary
import Mathlib.Tactic

/-! # Enumeration of the equality set of two full upper hulls

At most two end rays per chain remain after the finite-edge sweep. Each ray
is compared once with the opposing edges and rays. The resulting finite
description permits unbounded shared rays and coincident finite stretches.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

def endColumns (L : List Point) : List ℝ :=
  if h : L = [] then [] else [(L.head h).1,(L.getLast h).1]

def endRays (L : List Point) : List Point := (endColumns L).map (fun x => (x,roof L x))

def Ray (a p : Point) : Prop := p.1 = a.1 ∧ p.2 ≤ a.2

private theorem endColumn_iff {L : List Point} (hs : L.Pairwise (fun p q => p.1 < q.1)) (x : ℝ) :
    x ∈ endColumns L ↔ Spans L x ∧ ¬ InnerSpan L x := by
  by_cases h : L = []
  · simp [h,endColumns,Spans]
  let a := L.head h
  let b := L.getLast h
  have weak : L.Pairwise (fun p q => p.1 ≤ q.1) := hs.imp fun h => h.le
  have amin (q : Point) (hq : q ∈ L) : a.1 ≤ q.1 :=
    weak.rel_head_of_rel_head_head hq le_rfl
  have bmax (q : Point) (hq : q ∈ L) : q.1 ≤ b.1 :=
    weak.rel_getLast_of_rel_getLast_getLast hq le_rfl
  have ha : a ∈ L := List.head_mem h
  have hb : b ∈ L := List.getLast_mem h
  change x ∈ endColumns L ↔ _
  simp only [endColumns,h,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false]
  change x = a.1 ∨ x = b.1 ↔ Spans L x ∧ ¬ InnerSpan L x
  constructor
  · rintro (hx | hx) <;> subst x
    · exact ⟨⟨⟨a,ha,le_rfl⟩,⟨a,ha,le_rfl⟩⟩,fun ⟨⟨q,hq,llt⟩,_⟩ => (amin q hq).not_gt llt⟩
    · exact ⟨⟨⟨b,hb,le_rfl⟩,⟨b,hb,le_rfl⟩⟩,fun ⟨_,⟨q,hq,hlt⟩⟩ => (bmax q hq).not_gt hlt⟩
  · rintro ⟨⟨⟨q,hq,hqx⟩,⟨r,hr,hxr⟩⟩,hn⟩
    by_contra! he
    exact hn ⟨⟨a,ha,lt_of_le_of_ne ((amin q hq).trans hqx) he.1.symm⟩,
      ⟨b,hb,lt_of_le_of_ne (hxr.trans (bmax r hr)) he.2⟩⟩

theorem endRay_iff {L : List Point} (hs : L.Pairwise (fun p q => p.1 < q.1)) (p : Point) :
    EndRay L p ↔ ∃ a ∈ endRays L, Ray a p := by
  simp only [endRays,List.mem_map,Ray,EndRay]
  constructor
  · rintro ⟨h,hn,hy⟩
    exact ⟨_,⟨p.1,(endColumn_iff hs _).mpr ⟨h,hn⟩,rfl⟩,rfl,hy⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he,hy⟩
    rw [he]
    obtain ⟨h,hn⟩ := (endColumn_iff hs _).mp hx
    exact ⟨h,hn,hy⟩

inductive EqualityPiece where
  | finite (c : Contact)
  | point (p : Point)
  | down (tip : Point)

def EqualityPiece.On (c : EqualityPiece) (p : Point) : Prop :=
  match c with
  | .finite e => e.On p
  | .point q => p = q
  | .down a => Ray a p

def rayEdge (a : Point) (e : Edge) : Option EqualityPiece :=
  let y := edgeHeight e.l e.r a.1
  if a.1 ∈ Icc e.l.1 e.r.1 ∧ y ≤ a.2 then some (.point (a.1,y)) else none

def rayRay (a b : Point) : Option EqualityPiece :=
  if a.1 = b.1 then some (.down (a.1,min a.2 b.2)) else none

theorem rayEdge_spec (a : Point) (e : Edge) (p : Point) :
    (∃ c, rayEdge a e = some c ∧ c.On p) ↔ Ray a p ∧ e.On p := by
  simp only [rayEdge,Edge.On,Ray]
  split_ifs <;> simp [EqualityPiece.On,Prod.ext_iff] <;> grind

theorem rayRay_spec (a b p : Point) :
    (∃ c, rayRay a b = some c ∧ c.On p) ↔ Ray a p ∧ Ray b p := by
  simp only [rayRay,Ray]
  split_ifs <;> simp [EqualityPiece.On,Ray] <;> grind

def meetPairs {α β : Type} (f : α → β → Option EqualityPiece) (A : List α) (B : List β) :=
  A.flatMap (fun a => B.filterMap (f a))

private theorem meetPairs_spec {α β : Type} (f : α → β → Option EqualityPiece)
    (A : List α) (B : List β) (p : Point) (P : α → Point → Prop) (Q : β → Point → Prop)
    (spec : ∀ a b, (∃ c, f a b = some c ∧ c.On p) ↔ P a p ∧ Q b p) :
    (∃ c ∈ meetPairs f A B, c.On p) ↔ (∃ a ∈ A, P a p) ∧ ∃ b ∈ B, Q b p := by
  simp only [meetPairs,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨c,⟨a,ha,b,hb,hc⟩,hp⟩
    obtain ⟨h₁,h₂⟩ := (spec a b).mp ⟨c,hc,hp⟩
    exact ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩
  · rintro ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩
    obtain ⟨c,hc,hp⟩ := (spec a b).mpr ⟨h₁,h₂⟩
    exact ⟨c,⟨a,ha,b,hb,hc⟩,hp⟩

/-- The second component counts primitive edge-pair, ray-edge and ray-ray
tests made during enumeration. Extracting endpoints and edge lists also
takes linear scans. -/
def equalities (A B : List Point) : List EqualityPiece × ℕ :=
  let (finite,visits) := contacts A B
  let R := endRays A
  let T := endRays B
  (finite.map EqualityPiece.finite ++ meetPairs rayEdge R (edges B) ++
    meetPairs rayEdge T (edges A) ++ meetPairs rayRay R T,
    visits + R.length*(edges B).length + T.length*(edges A).length + R.length*T.length)

private theorem exists_append (A B : List EqualityPiece) (p : Point) :
    (∃ e ∈ A++B, e.On p) ↔ (∃ e ∈ A, e.On p) ∨ (∃ e ∈ B, e.On p) := by
  simp [List.mem_append]
  grind

private theorem four_cases (g h i j : Prop) : (((g ∧ h ∨ i ∧ h) ∨ j ∧ g) ∨ i ∧ j) ↔
    (g ∨ i) ∧ (h ∨ j) := by tauto

/-- No hypotheses on the input sets or their relative position. -/
theorem equalities_correct (S T : Finset Point) (p : Point) :
    (∃ c ∈ (equalities (UpperChain S) (UpperChain T)).1, c.On p) ↔
    p ∈ upperHull S ∧ p ∈ upperHull T := by
  let A := UpperChain S
  let B := UpperChain T
  have hA := upperChain_increasing S
  have hB := upperChain_increasing T
  have hf : (∃ e ∈ ((contacts A B).1.map EqualityPiece.finite), e.On p) ↔
      Graph (edges A) p ∧ Graph (edges B) p := by
    simpa [EqualityPiece.On] using contacts_correct hA hB p
  have left := meetPairs_spec rayEdge (endRays A) (edges B) p Ray Edge.On (fun a e => rayEdge_spec a e p)
  have right := meetPairs_spec rayEdge (endRays B) (edges A) p Ray Edge.On (fun a e => rayEdge_spec a e p)
  have vert := meetPairs_spec rayRay (endRays A) (endRays B) p Ray Ray (fun a b => rayRay_spec a b p)
  change (∃ c ∈ (contacts A B).1.map EqualityPiece.finite ++ meetPairs rayEdge (endRays A) (edges B) ++
    meetPairs rayEdge (endRays B) (edges A) ++ meetPairs rayRay (endRays A) (endRays B), c.On p) ↔ _
  rw [exists_append,exists_append,exists_append,hf,left,right,vert]
  rw [upperHull_iff_graph_or_ray,upperHull_iff_graph_or_ray,endRay_iff hA,endRay_iff hB]
  let ga := Graph (edges A) p
  let gb := Graph (edges B) p
  let ra := ∃ e ∈ endRays A, Ray e p
  let rb := ∃ e ∈ endRays B, Ray e p
  change (((ga ∧ gb ∨ ra ∧ gb) ∨ rb ∧ ga) ∨ ra ∧ rb) ↔ (ga ∨ ra) ∧ (gb ∨ rb)
  exact four_cases ga gb ra rb

private theorem rays_le_two (L : List Point) : (endRays L).length ≤ 2 := by
  by_cases h : L = [] <;> simp [endRays,endColumns,h]

private theorem meetPairs_length {α β : Type} (f : α → β → Option EqualityPiece)
    (A : List α) (B : List β) : (meetPairs f A B).length ≤ A.length*B.length := by
  induction A with
  | nil => simp [meetPairs]
  | cons a A ih =>
    change (B.filterMap (f a) ++ meetPairs f A B).length ≤ (A.length+1)*B.length
    rw [List.length_append,add_one_mul,Nat.add_comm (A.length*B.length)]
    exact Nat.add_le_add (List.length_filterMap_le ..) ih

theorem equalities_linear (A B : List Point) : (equalities A B).1.length ≤ (equalities A B).2 ∧
    (equalities A B).2 ≤ 3*(A.length+B.length)+4 := by
  have hf := contacts_linear A B
  constructor
  · simp only [equalities,List.length_append,List.length_map]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf.1 (meetPairs_length ..))
      (meetPairs_length ..)) (meetPairs_length ..)
  · simp only [equalities,edges_length]
    have h₁ := Nat.mul_le_mul_right B.length (rays_le_two A)
    have h₂ := Nat.mul_le_mul_right A.length (rays_le_two B)
    have h₃ := Nat.mul_le_mul (rays_le_two A) (rays_le_two B)
    omega

end DCH.Merger.Overlay

module

public import DCH.Merger.Roof
import Mathlib.Tactic

/-! The first-equality scan from an inverted left boundary (§9.2).
A pair of edge cursors advances until the first meeting or the right
site boundary. The cost depends on the consumed prefixes even when the
remaining chains are long. Coincident finite stretches return their first
column in the site. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

def firstOnPair (a b : Edge) (lo hi : ℝ) : Option Point :=
  match intersect a b with
  | none => none
  | some c =>
    let x := max lo c.lo
    if x ≤ min hi c.hi then some (x,edgeHeight c.edge.l c.edge.r x) else none

def Meeting (A B : List Edge) (lo hi : ℝ) (p : Point) : Prop :=
  p.1 ∈ Icc lo hi ∧ Graph A p ∧ Graph B p

def Earliest (P : Point → Prop) (result : Option Point) : Prop :=
  match result with
  | none => ∀ q, ¬ P q
  | some p => P p ∧ ∀ q, P q → p.1 ≤ q.1

theorem firstOnPair_spec (a b : Edge) (lo hi : ℝ) :
    Earliest (fun q => q.1 ∈ Icc lo hi ∧ a.On q ∧ b.On q) (firstOnPair a b lo hi) := by
  cases eq : intersect a b with
  | none =>
    simp only [firstOnPair,eq, Earliest]
    rintro q ⟨_,h⟩
    obtain ⟨c,hc,_⟩ := (intersect_spec a b q).mpr h
    simp [eq] at hc
  | some c =>
    have test (q : Point) : (a.On q ∧ b.On q) ↔ c.On q := by simpa [eq] using (intersect_spec a b q).symm
    simp only [firstOnPair,eq]
    split
    next ok =>
      constructor
      · refine ⟨⟨le_max_left ..,ok.trans (min_le_left ..)⟩,(test _).mpr ?_⟩
        exact ⟨⟨le_max_right ..,ok.trans (min_le_right ..)⟩,rfl⟩
      · intro q h; exact max_le h.1.1 ((test _).mp h.2).1.1
    next no =>
      rintro q ⟨h,h'⟩
      obtain ⟨hc,_⟩ := (test _).mp h'
      exact no ((max_le h.1 hc.1).trans (le_min h.2 hc.2))

/-- Suffix cursors are retained so their heads can supply the next site's
alignment edges. A failed end test costs a constant besides pair visits. -/
structure ScanResult where
  hit : Option Point
  left : List Edge
  right : List Edge
  visits : ℕ

def scanInversion (lo hi : ℝ) : List Edge → List Edge → ScanResult
  | [], B => ⟨none,[],B,0⟩
  | a::A, [] => ⟨none,a::A,[],0⟩
  | a::A, b::B =>
    match firstOnPair a b lo hi with
    | some p => ⟨some p,a::A,b::B,1⟩
    | none =>
      if hi ≤ min a.r.1 b.r.1 then ⟨none,a::A,b::B,1⟩
      else
        let next := if a.r.1 ≤ b.r.1 then scanInversion lo hi A (b::B)
          else scanInversion lo hi (a::A) B
        {next with visits := next.visits + 1}
termination_by A B => A.length+B.length
decreasing_by all_goals simp

theorem scanInversion_cost (lo hi : ℝ) (A B : List Edge) :
    let s := scanInversion lo hi A B
    s.left.IsSuffix A ∧ s.right.IsSuffix B ∧
      s.visits + s.left.length + s.right.length ≤ A.length+B.length+1 := by
  induction A,B using scanInversion.induct lo hi with
  | case1 B => simp [scanInversion]
  | case2 a A => simp [scanInversion]
  | case3 a A b B p found => simp [scanInversion,found]; omega
  | case4 a A b B no stop => simp [scanInversion,no,stop]; omega
  | case5 a A b B no stop ihL ihR =>
    by_cases le : a.r.1 ≤ b.r.1
    · obtain ⟨left,right,cost⟩ := ihL
      simp only [scanInversion,no,stop,le,↓reduceIte,List.length_cons] at *
      exact ⟨left.trans (List.suffix_cons ..),right,by omega⟩
    · obtain ⟨left,right,cost⟩ := ihR
      simp only [scanInversion,no,stop,le,↓reduceIte,List.length_cons] at *
      exact ⟨left,right.trans (List.suffix_cons ..),by omega⟩

private theorem head_contains {a : Edge} {A : List Edge} {p : Point}
    (ordered : (a::A).Pairwise Edge.Before) (valid : a.Valid) (hx : p.1 ≤ a.r.1)
    (g : Graph (a::A) p) : a.On p := by
  obtain ⟨f,hf,hp⟩ := g
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hp
  rcases (List.pairwise_cons.mp ordered).1 f hf with h | h
  · exact ((h.trans_le hp.1.1).not_ge hx).elim
  · have eq : p.1 = f.l.1 := (hx.trans_eq (congrArg Prod.fst h)).antisymm hp.1.1
    rw [Edge.at_left hp eq,←h]
    exact Edge.on_right valid

theorem earliest_congr {P Q : Point → Prop} {o : Option Point}
    (h : ∀ q, P q ↔ Q q) : Earliest P o ↔ Earliest Q o := by
  cases o <;> simp only [Earliest,h]

theorem scanInversion_correct (lo hi : ℝ) (A B : List Edge)
    (oa : A.Pairwise Edge.Before) (ob : B.Pairwise Edge.Before)
    (va : ∀ a ∈ A, a.Valid) (vb : ∀ b ∈ B, b.Valid) :
    Earliest (Meeting A B lo hi) (scanInversion lo hi A B).hit := by
  cases A with
  | nil => simp [scanInversion,Earliest,Meeting,Graph]
  | cons a A =>
    cases B with
    | nil => simp [scanInversion,Earliest,Meeting,Graph]
    | cons b B =>
      have pair := firstOnPair_spec a b lo hi
      have first {p : Point} (meet : Meeting (a::A) (b::B) lo hi p) (x : p.1 ≤ min a.r.1 b.r.1) :
          a.On p ∧ b.On p :=
        ⟨head_contains oa (va a (by simp)) (x.trans (min_le_left ..)) meet.2.1,
         head_contains ob (vb b (by simp)) (x.trans (min_le_right ..)) meet.2.2⟩
      cases found : firstOnPair a b lo hi with
      | some p =>
        simp only [scanInversion,found,Earliest] at *
        obtain ⟨⟨bound,ha,hb⟩,minimal⟩ := pair
        refine ⟨⟨bound,⟨a,by simp,ha⟩,⟨b,by simp,hb⟩⟩,fun q meet => ?_⟩
        by_contra! earlier
        exact earlier.not_ge (minimal q ⟨meet.1,first meet (earlier.le.trans (le_min ha.1.2 hb.1.2))⟩)
      | none =>
        rw [found] at pair
        by_cases stop : hi ≤ min a.r.1 b.r.1
        · simp only [scanInversion,found,stop,↓reduceIte,Earliest]
          intro q meet
          exact pair q ⟨meet.1,first meet (meet.1.2.trans stop)⟩
        · by_cases le : a.r.1 ≤ b.r.1
          · simp only [scanInversion,found,stop,le,↓reduceIte]
            apply (earliest_congr (P := Meeting A (b::B) lo hi) ?_).mp
              (scanInversion_correct lo hi A (b::B) oa.tail ob (fun e h => va e (by simp [h])) vb)
            intro q
            refine ⟨fun ⟨x,⟨e,he,hy⟩,z⟩ => ⟨x,⟨e,by simp [he],hy⟩,z⟩,fun meet => ?_⟩
            obtain ⟨e,he,hq⟩ := meet.2.1
            rcases List.mem_cons.mp he with rfl | he
            · exact (pair q ⟨meet.1,first meet (le_min hq.1.2 (hq.1.2.trans le))⟩).elim
            · exact ⟨meet.1,⟨_,he,hq⟩,meet.2.2⟩
          · simp only [scanInversion,found,stop,le,↓reduceIte]
            apply (earliest_congr (P := Meeting (a::A) B lo hi) ?_).mp
              (scanInversion_correct lo hi (a::A) B oa ob.tail va (fun e h => vb e (by simp [h])))
            intro q
            refine ⟨fun ⟨x,y,⟨e,he,hy⟩⟩ => ⟨x,y,⟨e,by simp [he],hy⟩⟩,fun meet => ?_⟩
            obtain ⟨e,he,hq⟩ := meet.2.2
            rcases List.mem_cons.mp he with rfl | he
            · exact (pair q ⟨meet.1,first meet (le_min (hq.1.2.trans (le_of_not_ge le)) hq.1.2)⟩).elim
            · exact ⟨meet.1,meet.2.1,⟨_,he,hq⟩⟩
termination_by A.length+B.length
decreasing_by all_goals subst_vars; simp

end DCH.Merger.Overlay

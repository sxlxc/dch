module

public import DCH.Merger.Equality
import Mathlib.Tactic

/-! Ordered contact intervals of the two finite polygonal roofs. The two
generating edges are retained in each record so that opening polarity can
be read without an additional search. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

structure RoofContact where
  a : Edge
  b : Edge
  c : Contact

def contactRecord (p : Edge × Edge) := (intersect p.1 p.2).map (fun c => RoofContact.mk p.1 p.2 c)

def meetings (A B : List Point) := (sweep (edges A) (edges B)).filterMap contactRecord

theorem sweep_sources {p : Edge × Edge} {A B : List Edge} (mem : p ∈ sweep A B) : p.1 ∈ A ∧ p.2 ∈ B := by
  match A,B with
  | [],_ => simp [sweep] at mem
  | _::_,[] => simp [sweep] at mem
  | a::A,b::B =>
    rw [sweep] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨List.mem_cons_self,List.mem_cons_self⟩
    · split at mem
      · have ⟨ha,hb⟩ := sweep_sources mem
        exact ⟨.tail _ ha,hb⟩
      · have ⟨ha,hb⟩ := sweep_sources mem
        exact ⟨ha,.tail _ hb⟩
termination_by A.length+B.length
decreasing_by all_goals simp

theorem intersect_bounds {a b : Edge} {c : Contact} (hit : intersect a b = some c) :
    c.edge = a ∧ c.lo ≤ c.hi ∧ a.l.1 ≤ c.lo ∧ b.l.1 ≤ c.lo ∧ c.hi ≤ a.r.1 ∧ c.hi ≤ b.r.1 := by
  dsimp only [intersect] at hit
  split_ifs at hit <;> injection hit with h <;> subst c <;> grind

theorem record_info {A B : List Point} {m : RoofContact} (member : m ∈ meetings A B) :
    m.a ∈ edges A ∧ m.b ∈ edges B ∧ intersect m.a m.b = some m.c := by
  obtain ⟨p,hp,hm⟩ := List.mem_filterMap.mp member
  obtain ⟨c,ic,rfl⟩ := Option.map_eq_some_iff.mp hm
  have src := sweep_sources hp
  exact ⟨src.1,src.2,ic⟩

def ClosedBefore (a b : RoofContact) := a.c.hi ≤ b.c.lo

private theorem record_order (A B : List Edge) (oa : A.Pairwise Edge.Before) (ob : B.Pairwise Edge.Before) :
    ((sweep A B).filterMap contactRecord).Pairwise ClosedBefore := by
  match A,B with
  | [],_ => simp [sweep]
  | _::_,[] => simp [sweep]
  | a::A,b::B =>
    obtain ⟨fa,sa⟩ := List.pairwise_cons.mp oa
    obtain ⟨fb,sb⟩ := List.pairwise_cons.mp ob
    rw [sweep]
    by_cases step : a.r.1 ≤ b.r.1
    · rw [ite_eq_left step]
      have rest := record_order A (b::B) sa ob
      cases ic : intersect a b with
      | none => simpa [contactRecord,ic] using rest
      | some c =>
        simp only [List.filterMap_cons,contactRecord,ic,Option.map_some,List.pairwise_cons]
        refine ⟨?_,rest⟩
        intro m hm
        obtain ⟨p,hp,hm⟩ := List.mem_filterMap.mp hm
        obtain ⟨d,id,rfl⟩ := Option.map_eq_some_iff.mp hm
        have hd := intersect_bounds id
        have h := (intersect_bounds ic).2.2.2.2.1
        rcases fa p.1 (sweep_sources hp).1 with lt | eq
        · exact h.trans (lt.le.trans hd.2.2.1)
        · exact h.trans ((congrArg Prod.fst eq).le.trans hd.2.2.1)
    · rw [ite_eq_right step]
      have rest := record_order (a::A) B oa sb
      cases ic : intersect a b with
      | none => simpa [contactRecord,ic] using rest
      | some c =>
        simp only [List.filterMap_cons,contactRecord,ic,Option.map_some,List.pairwise_cons]
        refine ⟨?_,rest⟩
        intro m hm
        obtain ⟨p,hp,hm⟩ := List.mem_filterMap.mp hm
        obtain ⟨d,id,rfl⟩ := Option.map_eq_some_iff.mp hm
        have hd := intersect_bounds id
        have h := (intersect_bounds ic).2.2.2.2.2
        rcases fb p.2 (sweep_sources hp).2 with lt | eq
        · exact h.trans (lt.le.trans hd.2.2.2.1)
        · exact h.trans ((congrArg Prod.fst eq).le.trans hd.2.2.2.1)
termination_by A.length+B.length
decreasing_by all_goals simp

theorem meetings_ordered {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) : (meetings A B).Pairwise ClosedBefore :=
  record_order _ _ (edges_ordered ha).2 (edges_ordered hb).2

theorem meetings_correct {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) (p : Point) :
    (∃ m ∈ meetings A B, m.c.On p) ↔ Graph (edges A) p ∧ Graph (edges B) p := by
  rw [←contacts_correct ha hb p]
  simp only [meetings,contacts,List.mem_filterMap,contactRecord,Option.map_eq_some_iff]
  grind

theorem meetings_linear (A B : List Point) :
    (meetings A B).length ≤ (sweep (edges A) (edges B)).length ∧
      (sweep (edges A) (edges B)).length ≤ A.length+B.length :=
  ⟨List.length_filterMap_le ..,by simpa [edges_length] using sweep_linear (edges A) (edges B)⟩

end DCH.Merger.Overlay

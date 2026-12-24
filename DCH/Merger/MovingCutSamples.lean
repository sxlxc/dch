module

public import DCH.Merger.MovingCutEdge
import Mathlib.Tactic

/-! Produce the ordered projected vertices and strict cutting points of
the moving shortcut chain. Each original edge emits at most three
samples from a constant number of affine comparisons. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

def markedEdges : List MarkedVertex → List (MarkedVertex × MarkedVertex)
  | [] => []
  | [p] => [(p,p)]
  | p::q::V => (p,q)::markedEdges (q::V)

def markedEdge (z : MarkedVertex × MarkedVertex) : Edge := ⟨z.1.p,z.2.p⟩

@[simp] theorem markedEdges_first (V : List MarkedVertex) : (markedEdges V).map Prod.fst=V := by
  induction V using markedEdges.induct <;> simp_all [markedEdges]

@[simp] theorem markedEdges_original (V : List MarkedVertex) : (markedEdges V).map markedEdge=edges (V.map MarkedVertex.p) := by
  induction V using markedEdges.induct <;> simp_all [markedEdges,markedEdge,edges]

theorem markedEdges_ends {V : List MarkedVertex} {z : MarkedVertex × MarkedVertex} (h : z ∈ markedEdges V) :
    z.1 ∈ V ∧ z.2 ∈ V := by
  induction V using markedEdges.induct with
  | case1 => simp [markedEdges] at h
  | case2 a =>
    obtain rfl : z=(a,a) := by simpa [markedEdges] using h
    simp
  | case3 a b L ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · simp
    · have ⟨l,r⟩ := ih tail
      exact ⟨.tail _ l,.tail _ r⟩

def sortPair : Option Point → Option Point → List Point
  | none,o | o,none => o.toList
  | some p,some q => if p.1≤q.1 then [p,q] else [q,p]

theorem mem_sortPair (l r : Option Point) (p : Point) : p ∈ sortPair l r ↔ l=some p ∨ r=some p := by
  cases l <;> cases r <;> simp [sortPair,eq_comm]; split <;> simp [or_comm]

theorem sortPair_length (l r : Option Point) : (sortPair l r).length ≤ 2 := by
  cases l <;> cases r <;> simp [sortPair]; split <;> simp

theorem sortPair_order (l r : Option Point) : (sortPair l r).Pairwise fun a b => a.1 ≤ b.1 := by
  cases l <;> cases r <;> simp [sortPair]; split <;> simp_all; grind

def cutSamples (z : MarkedVertex × MarkedVertex) : List Point :=
  z.1.project :: sortPair (z.1.owner.bind (markedEdge z).cross) (z.2.owner.bind (markedEdge z).cross)

theorem mem_cutSamples (z : MarkedVertex × MarkedVertex) (p : Point) :
    p ∈ cutSamples z ↔ p=z.1.project ∨ ∃ k, (z.1.owner=some k ∨ z.2.owner=some k) ∧ (markedEdge z).cross k=some p := by
  simp only [cutSamples,List.mem_cons,mem_sortPair,Option.bind_eq_some_iff]
  grind

theorem cutSamples_range {z : MarkedVertex × MarkedVertex} (ord : z.1.p.1 ≤ z.2.p.1) {p : Point}
    (mem : p ∈ cutSamples z) : p.1 ∈ Icc z.1.p.1 z.2.p.1 := by
  rcases (mem_cutSamples z p).mp mem with rfl|⟨k,_,found⟩
  · exact ⟨by simp,by simpa using ord⟩
  · obtain ⟨l,r,_⟩ := Edge.cross_spec.mp found
    exact ⟨l.le,r.le⟩

theorem cutSamples_order (z : MarkedVertex × MarkedVertex) : (cutSamples z).Pairwise fun a b => a.1 ≤ b.1 := by
  refine List.pairwise_cons.mpr ⟨?_,sortPair_order ..⟩
  intro p hp
  rw [MarkedVertex.project_x]
  rw [mem_sortPair] at hp
  rcases hp with h|h <;> obtain ⟨k,_,found⟩ := Option.bind_eq_some_iff.mp h <;> exact (Edge.cross_spec.mp found).1.le

def allCutSamples (V : List MarkedVertex) := (markedEdges V).flatMap cutSamples

theorem samples_length (V : List MarkedVertex) : (allCutSamples V).length ≤ 3*V.length := by
  have len (L : List (MarkedVertex × MarkedVertex)) : (L.flatMap cutSamples).length ≤ 3*L.length := by
    induction L with
    | nil => simp
    | cons z L ih =>
      have := sortPair_length (z.1.owner.bind (markedEdge z).cross) (z.2.owner.bind (markedEdge z).cross)
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      change (_+1)+(L.flatMap cutSamples).length ≤ 3*(L.length+1)
      omega
  have length : (markedEdges V).length=V.length := by simpa only [List.length_map] using congrArg List.length (markedEdges_first V)
  exact (len (markedEdges V)).trans_eq (congrArg (3*·) length)

theorem samples_order (V : List MarkedVertex) (ord : V.Pairwise (fun a b => a.p.1 < b.p.1)) :
    (allCutSamples V).Pairwise fun a b => a.1 ≤ b.1 := by
  have sort : (V.map MarkedVertex.p).Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mpr ord
  obtain ⟨ok,before⟩ := edges_ordered sort
  rw [←markedEdges_original] at ok before
  rw [List.pairwise_map] at before
  have bounds {z : MarkedVertex × MarkedVertex} (m : z ∈ markedEdges V) : z.1.p.1 ≤ z.2.p.1 := by
    rcases ok (markedEdge z) (List.mem_map_of_mem m) with lt|eq
    · exact lt.le
    · exact (congrArg Prod.fst eq).le
  apply List.pairwise_flatMap.mpr ⟨fun z _ => cutSamples_order z,?_⟩
  apply (List.pairwise_iff_getElem.mpr ?_)
  intro i j hi hj lt
  let a := (markedEdges V)[i]
  let b := (markedEdges V)[j]
  have al := bounds (List.getElem_mem hi)
  have br := bounds (List.getElem_mem hj)
  have gap : a.2.p.1 ≤ b.1.p.1 := by
    rcases before.rel_getElem_of_lt hi hj lt with le|eq
    · exact le.le
    · exact (congrArg Prod.fst eq).le
  intro p hp q hq
  exact (cutSamples_range al hp).2.trans (gap.trans (cutSamples_range br hq).1)

end DCH.Merger.Overlay

module

public import DCH.Kinetic.ChainLookup

/-! Replacing an interval consisting of a vertex and its two optional
neighbors. Remove the two neighbors, then replace the still-present central
leaf. Every search traverses a tree of at most the original size. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger Cslib.Algorithms.Lean

abbrev Index := Option (Root Neighbors)

def atPoint (s : Index) (p : Point) : TimeM ℕ (Option Neighbors) :=
  ⟨s.map (fun t => findLeaf (xAt p) t.tree),3*height s+1⟩

theorem atPoint_ok {s : Index} {l r : List Neighbors} {v : Neighbors}
    (src : sequence s = l++v::r) (sorted : Descending (sequence s)) :
    (atPoint s v.point).ret = some v := by
  cases s with
  | none => simp [sequence] at src
  | some t => exact congrArg some (lookup_at src sorted)

def writeAt (s : Index) (p : Point) (new : List Neighbors) : TimeM ℕ Index :=
  match s with
  | none => ⟨none,1⟩
  | some t =>
    let z := replace t (xAt p) new
    ⟨z.1,z.2⟩

theorem writeAt_spec {s : Index} {l r : List Neighbors} {v : Neighbors}
    (src : sequence s = l++v::r) (sorted : Descending (sequence s)) (new : List Neighbors) :
    sequence (writeAt s v.point new).ret = l++new++r := by
  cases s with
  | none => simp [sequence] at src
  | some t => exact rewrite_at src sorted new

theorem writeAt_cost (s : Index) (p : Point) (new : List Neighbors) :
    (writeAt s p new).time ≤ 35*(sequence s).length.log2 + 8*new.length + 2 := by
  cases s with
  | none => change 1 ≤ _; omega
  | some t => exact (replace_ok t (xAt p) new).2

def strip (s : Index) (point : Option Point) : TimeM ℕ Index :=
  match point with
  | none => ⟨s,1⟩
  | some p => writeAt s p []

theorem strip_spec {s : Index} (l r : List Neighbors) (v : Option Neighbors)
    (src : sequence s = l++v.toList++r) (sorted : Descending (sequence s)) :
    sequence (strip s (v.map Neighbors.point)).ret = l++r ∧
    Descending (sequence (strip s (v.map Neighbors.point)).ret) ∧
    (strip s (v.map Neighbors.point)).time ≤ 35*(sequence s).length.log2+2 ∧
    (sequence (strip s (v.map Neighbors.point)).ret).length ≤ (sequence s).length := by
  cases v with
  | none => exact ⟨by simpa [strip] using src,sorted,by change 1 ≤ _; omega,le_rfl⟩
  | some a =>
    have shape : sequence s = l++a::r := by simpa using src
    have out : sequence (strip s ((some a).map Neighbors.point)).ret = l++r := by
      simpa [strip] using writeAt_spec shape sorted []
    refine ⟨out,?_,by simpa [strip] using writeAt_cost s a.point [],?_⟩
    · rw [out]
      rw [shape] at sorted
      exact sorted.sublist ((List.sublist_cons_self a r).append_left l)
    · rw [out,shape]
      simp

def writeWindow (s : Index) (p : Point) (upper lower : Option Point) (new : List Neighbors) : TimeM ℕ Index := do
  let s₁ ← strip s upper
  let s₂ ← strip s₁ lower
  writeAt s₂ p new

theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le pos.ne').trans h)

theorem writeWindow_spec {s : Index} (l r : List Neighbors) (hi lo : Option Neighbors) (p : Neighbors)
    (src : sequence s = l ++ hi.toList ++ [p] ++ lo.toList ++ r) (sorted : Descending (sequence s))
    (new : List Neighbors) :
    let z := writeWindow s p.point (hi.map Neighbors.point) (lo.map Neighbors.point) new
    sequence z.ret = l++new++r ∧ z.time ≤ 105*(sequence s).length.log2+8*new.length+6 := by
  let one := strip s (hi.map Neighbors.point)
  obtain ⟨after₁,sort₁,t₁,size₁⟩ := strip_spec l (p::(lo.toList++r)) hi
    (by simpa [List.append_assoc] using src) sorted
  change sequence one.ret = _ at after₁
  let two := strip one.ret (lo.map Neighbors.point)
  obtain ⟨after₂,sort₂,t₂,size₂⟩ := strip_spec (l++[p]) r lo
    (by simpa [List.append_assoc] using after₁) sort₁
  change sequence two.ret = _ at after₂
  have out := writeAt_spec (by simpa using after₂ : sequence two.ret = l++p::r) sort₂ new
  refine ⟨out,?_⟩
  have cost := writeAt_cost two.ret p.point new
  change one.time ≤ _ at t₁
  change two.time ≤ 35*(sequence one.ret).length.log2+2 at t₂
  change (sequence one.ret).length ≤ _ at size₁
  change (sequence two.ret).length ≤ (sequence one.ret).length at size₂
  have a := log2_mono size₁
  have b := log2_mono (size₂.trans size₁)
  change one.time + (two.time + (writeAt two.ret p.point new).time) ≤ _
  omega

end DCH.Kinetic.ChainTree

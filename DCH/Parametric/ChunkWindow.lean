module

public import DCH.Parametric.ChunkIndex

/-! Replacing up to three adjacent chunk names retains all exterior tree
leaves. The physical edit takes logarithmic time plus output size. -/

@[expose] public section
noncomputable section

namespace DCH.Parametric.Outer.Catalog
open Kinetic ChainTree Cslib.Algorithms.Lean
def strip (s : Tree) (point : Option Point) : TimeM ℕ Tree :=
  match point with
  | none => ⟨s,1⟩
  | some p => Catalog.edit s p []

theorem strip_spec {s : Tree} (l r : List Piece) (v : Option Piece)
    (src : sequence s = l++v.toList++r) (sorted : ordered (sequence s)) :
    sequence (strip s (v.map Piece.last)).ret = l++r ∧
    ordered (sequence (strip s (v.map Piece.last)).ret) ∧
    (strip s (v.map Piece.last)).time ≤ 35*(sequence s).length.log2+2 ∧
    (sequence (strip s (v.map Piece.last)).ret).length ≤ (sequence s).length := by
  cases v with
  | none => exact ⟨by simpa [strip] using src,sorted,by change 1 ≤ _; omega,le_rfl⟩
  | some a =>
    have shape : sequence s = l++a::r := by simpa using src
    have out : sequence (strip s ((some a).map Piece.last)).ret = l++r := by
      simpa [strip] using edit_ok shape sorted []
    refine ⟨out,?_,by simpa [strip] using edit_cost s a.last [],?_⟩
    · rw [out]
      rw [shape] at sorted
      exact sorted.sublist ((List.sublist_cons_self a r).append_left l)
    · rw [out,shape]
      simp

def writeWindow (s : Tree) (p : Point) (upper lower : Option Point) (new : List Piece) : TimeM ℕ Tree := do
  let s₁ ← strip s upper
  let s₂ ← strip s₁ lower
  Catalog.edit s₂ p new

theorem writeWindow_spec {s : Tree} (l r : List Piece) (hi lo : Option Piece) (p : Piece)
    (src : sequence s = l ++ hi.toList ++ [p] ++ lo.toList ++ r) (sorted : ordered (sequence s))
    (new : List Piece) :
    let z := writeWindow s p.last (hi.map Piece.last) (lo.map Piece.last) new
    sequence z.ret = l++new++r ∧ z.time ≤ 105*(sequence s).length.log2+8*new.length+6 := by
  let one := strip s (hi.map Piece.last)
  obtain ⟨after₁,sort₁,t₁,size₁⟩ := strip_spec l (p::(lo.toList++r)) hi
    (by simpa [List.append_assoc] using src) sorted
  change sequence one.ret = _ at after₁
  let two := strip one.ret (lo.map Piece.last)
  obtain ⟨after₂,sort₂,t₂,size₂⟩ := strip_spec (l++[p]) r lo
    (by simpa [List.append_assoc] using after₁) sort₁
  change sequence two.ret = _ at after₂
  have out := edit_ok (by simpa using after₂ : sequence two.ret = l++p::r) sort₂ new
  refine ⟨out,?_⟩
  have cost := edit_cost two.ret p.last new
  change one.time ≤ _ at t₁
  change two.time ≤ 35*(sequence one.ret).length.log2+2 at t₂
  change (sequence one.ret).length ≤ _ at size₁
  change (sequence two.ret).length ≤ (sequence one.ret).length at size₂
  have a := log2_mono size₁
  have b := log2_mono (size₂.trans size₁)
  change one.time + (two.time + (Catalog.edit two.ret p.last new).time) ≤ _
  omega


end DCH.Parametric.Outer.Catalog

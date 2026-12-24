module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOutside
import Mathlib.Tactic

/-! The raw roof agrees on every exterior abscissa, including beyond the ends of the chain. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


variable {head xs ys tail : List Point} {x₀ : ℝ}

theorem prior_roof (nonempty : head ≠ []) (before : x₀ < left.1) (xs ys : List Point) :
    roof (head ++ left::xs) x₀ = roof (head ++ left::ys) x₀ := by
  induction head with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp [roof,before.le]
    | cons b u =>
      simp only [List.cons_append,roof]
      split
      · rfl
      exact ih (List.cons_ne_nil _ _)

theorem later_roof
    (inc : (head ++ right::xs).Pairwise fun a b => a.1 < b.1) (after : right.1 < x₀) :
    roof (head ++ right::xs) x₀ = roof (right::xs) x₀ := by
  induction head with
  | nil => rfl
  | cons a t ih =>
    rw [List.cons_append,List.pairwise_cons] at inc
    cases t with
    | nil => simp [roof,not_le.mpr after]
    | cons b u =>
      have lt : b.1 < right.1 := (List.pairwise_cons.mp inc.2).1 _ (by simp)
      conv_lhs =>
        rw [List.cons_append,List.cons_append,roof,ite_eq_right (not_le.mpr (lt.trans after))]
      exact ih inc.2

namespace Cover
variable (m : Cover S V T H L view left right)
include m

theorem prelude (g : History.Guarded τ S V T H L ss us view left right own) :
    view.prefixPart ≠ [] := by
  intro bad
  have inc := m.valid.before.increasing
  have mem := (m.valid.before.vertices _).mpr g.pair.i.edge.1
  have lt : g.pair.i.l.1 < left.1 :=
    (g.pair.i.column.1.trans_eq (congrArg Prod.fst g.pair.strip.lo)).trans_le g.faces.low.1
  simp only [SpliceView.oldList,bad,List.nil_append,m.west,Option.toList_some,
    List.cons_append,List.pairwise_cons] at inc mem
  rcases List.mem_cons.mp mem with eq|rest
  · exact lt.ne (congrArg Prod.fst eq)
  exact lt.asymm (inc.1 _ rest)

theorem same_roof (pre : view.prefixPart ≠ []) (outside : x₀ < left.1 ∨ right.1 < x₀) :
    roof (UpperChain V) x₀ = roof (UpperChain T) x₀ := by
  rw [←m.valid.before.canonical,←m.valid.after.canonical]
  rcases outside with lo|hi
  · simp only [SpliceView.oldList,SpliceView.newList,m.west,Option.toList_some,
      List.append_assoc,List.singleton_append]
    exact prior_roof pre lo _ _
  have low := m.valid.before.increasing
  have high := m.valid.after.increasing
  simp only [SpliceView.oldList,SpliceView.newList,m.east,Option.toList_some,
    List.append_assoc _ [right] view.suffixPart,List.singleton_append] at low high ⊢
  change ((_ : List Point) ++ right :: view.suffixPart).Pairwise _ at low high
  have same := (later_roof low hi).trans (later_roof high hi).symm
  exact same

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

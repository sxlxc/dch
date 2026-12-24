module

public import DCH.Merger.TieEdit
import Mathlib.Tactic

/-! Compute the difference of two encoded visible lists. An internal change of owner returns exactly one locator. A disappearing coordinate returns exactly the ordinary report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

theorem visible_point (m : p∈I.visible) : p∈I.points :=
  upperVertices_subset _ (mem_upperChain.mp m)

theorem Coding.same (C : Coding R) (m : p∈R) (n : q∈R)
    (eq : C.top I H p=C.top J K q) : p=q ∧ leader I H p=leader J K q := by
  have e := C.injective (show key I H p∈pool R from mem_pool.mpr m)
    (show key J K q∈pool R from mem_pool.mpr n) eq
  exact ⟨congrArg Mark.pt e,by simpa only [key,mark_side] using congrArg Mark.side e⟩

theorem Coding.report_gone (C : Coding R) (one : I.points⊆R) (two : J.points⊆R)
    (before : Guarded I) (after : Guarded J) (gone : p∉J.visible)
    (same : ∀q∈I.visible,q≠p → C.top J K q=C.top I H q) :
    (C.paint H I).report (C.paint K J)=(I.report J).map (C.top J K) := by
  rw [Inputs.report,C.visible one before,C.visible two after,List.filter_map,Inputs.report]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro q m
  have eq : C.top J K q∈I.visible.map (C.top I H) ↔ q∈I.visible := by
    constructor
    · intro e
      obtain ⟨a,n,h⟩ := List.mem_map.mp e
      exact (C.same (one (visible_point n)) (two (visible_point m)) h).1 ▸ n
    · intro n
      rw [same q n (fun h => gone (h ▸ m))]
      exact List.mem_map_of_mem n
  simp only [Function.comp_apply,eq]

theorem Coding.report_same (C : Coding R) (one : I.points⊆R) (two : J.points⊆R)
    (before : Guarded I) (after : Guarded J) (m : p∈I.visible) (kept : J.visible=I.visible)
    (diff : leader I H p≠leader J K p)
    (same : ∀q∈I.visible,q≠p → C.top J K q=C.top I H q) :
    (C.paint H I).report (C.paint K J)=[C.top J K p] := by
  rw [Inputs.report,C.visible one before,C.visible two after,kept,List.filter_map]
  let test := (fun q => decide (q∉I.visible.map (C.top I H))) ∘ C.top J K
  have yes : test p=true := by
    apply decide_eq_true
    intro old
    obtain ⟨q,n,e⟩ := List.mem_map.mp old
    obtain ⟨rfl,bad⟩ := C.same (one (visible_point n)) (two (visible_point (kept.symm ▸ m))) e
    exact diff bad
  have no (q : Point) (mq : q∈I.visible) (ne : q≠p) : test q=false := by
    have found : C.top J K q∈I.visible.map (C.top I H) :=
      List.mem_map.mpr ⟨q,mq,(same q mq ne).symm⟩
    exact decide_eq_false (not_not.mpr found)
  have singleton : I.visible.filter test=[p] := by
    obtain ⟨xs,ys,eq⟩ := List.append_of_mem m
    have inc : I.visible.Pairwise (fun a b => a.1<b.1) := upperChain_increasing _
    rw [eq] at inc no ⊢
    have left : xs.filter test=[] := List.filter_eq_nil_iff.mpr (fun q h => by
      have lt := (List.pairwise_append.mp inc).2.2 q h p List.mem_cons_self
      rw [no q (List.mem_append_left _ h) (fun e => lt.ne (congrArg Prod.fst e))]
      decide)
    have right : ys.filter test=[] := List.filter_eq_nil_iff.mpr (fun q h => by
      have lt := (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 q h
      rw [no q (List.mem_append_right _ (.tail _ h)) (fun e => lt.ne' (congrArg Prod.fst e))]
      decide)
    simp [List.filter_append,left,right,yes]
  rw [singleton]
  rfl

end DCH.Merger.Tie

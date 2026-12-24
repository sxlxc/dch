module

public import DCH.Incremental.InsertionBounds
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Report the obsolete records. Every descent at a surviving record
visits just one child. At a removed record both children are visited. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger RBTree RBNode

def obsolete (p : Point) : Tree → List Neighbors × ℕ
  | .nil => ([],1)
  | .node _ l v r =>
    if keep true p v then
      let (xs,n) := obsolete p r
      (xs,n+1)
    else if keep false p v then
      let (xs,n) := obsolete p l
      (xs,n+1)
    else
      let (xs,m) := obsolete p l
      let (ys,n) := obsolete p r
      (xs ++ v::ys,m+n+xs.length+1)

private theorem obsolete_aux {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S)
    (t : Tree) (ord : t.Ordered order) (sub : ∀ q ∈ t, q ∈ T) :
    (obsolete p t).1 = t.toList.filter (fun v => !(keep true p v || keep false p v)) := by
  induction t with
  | nil => simp [obsolete]
  | node c l v r il ir =>
    obtain ⟨al,ar,lo,ro⟩ := (RBNode.Ordered.eq_2 .. ▸ ord)
    simp only [mem_node] at sub
    have vl : ∀ q ∈ l, q ∈ T := fun q h => sub q (.inr (.inl h))
    have vr : ∀ q ∈ r, q ∈ T := fun q h => sub q (.inr (.inr h))
    have vm := sub v (.inl rfl)
    specialize il lo vl
    specialize ir ro vr
    simp only [obsolete,toList_node,List.filter_append,List.filter_cons]
    split
    next h =>
      have kept := (keep_iff rep fresh true vm).mp h
      have empty : l.toList.filter (fun q => !(keep true p q || keep false p q)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have m := mem_toList.mp hq
        have lt : key q < key v := compare_lt_iff_lt.mp ((All_def.mp al) q m).1
        have yes := (keep_iff rep fresh true (vl _ m)).mpr
          ⟨lt.trans kept.1,surviving_left (rep.valid _ (vl _ m)).vertex kept.2 lt kept.1⟩
        simp [yes]
      rw [empty]; simp [ir,h]
    next h =>
      split
      next h' =>
        have kept := (keep_iff rep fresh false vm).mp h'
        have empty : r.toList.filter (fun q => !(keep true p q || keep false p q)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          have m := mem_toList.mp hq
          have lt : key v < key q := compare_lt_iff_lt.mp ((All_def.mp ar) q m).1
          have yes := (keep_iff rep fresh false (vr _ m)).mpr
            ⟨kept.1.trans lt,surviving_right (rep.valid _ (vr _ m)).vertex kept.2 lt kept.1⟩
          simp [yes]
        rw [empty]; simp [il,h']
      next h' => simp [il,ir,h,h']

theorem obsolete_spec {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S) :
    (obsolete p T).1 = T.toList.filter (fun v => !(keep true p v || keep false p v)) :=
  obsolete_aux rep fresh T rep.wf.out.1 (fun _ h => h)

theorem obsolete_cost (p : Point) (t : Tree) :
    (obsolete p t).2 ≤ ((obsolete p t).1.length+1)*(2*t.depth+1) := by
  induction t with
  | nil => simp [obsolete,depth]
  | node c l v r il ir =>
    have ld : l.depth ≤ max l.depth r.depth := le_max_left _ _
    have rd : r.depth ≤ max l.depth r.depth := le_max_right _ _
    have ml := Nat.mul_le_mul_left ((obsolete p l).1.length+1) (show 2*l.depth+1 ≤ 2*max l.depth r.depth+1 by omega)
    have mr := Nat.mul_le_mul_left ((obsolete p r).1.length+1) (show 2*r.depth+1 ≤ 2*max l.depth r.depth+1 by omega)
    have lbound := il.trans ml
    have rbound := ir.trans mr
    simp only [obsolete,depth]
    split <;> (try split) <;> simp only [List.length_append,List.length_cons] <;> nlinarith

end DCH.Incremental

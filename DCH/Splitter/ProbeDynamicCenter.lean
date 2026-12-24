module

public import DCH.Splitter.ProbeDynamicTransfer
import Mathlib.Tactic

/-! When activation selected the short central bracket, expose exactly one endpoint of each wing. The successful split pushes only the shortened fresh packet, with the pivot shared by the two child layouts. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {l r : Tower α 0} {fresh : List α} {i n : ℕ}

def peel (d : Bool) (t : Tower α 0) :=
  let z := pop d t
  (z.2.1,z.1.toList.map Block.lo,z.2.2)

theorem peel_spec (d : Bool) (t : Tower α 0) :
    let z := peel d t
    items t=(if d then items z.1++z.2.1 else z.2.1++items z.1) ∧
      z.2.1.length=min 1 (items t).length ∧ z.2.2+bank z.1≤bank t+4 := by
  obtain ⟨empty_,seq,fee⟩ := pop_spec d t
  have eq : items t=(if d then items (peel d t).1++(peel d t).2.1
                    else (peel d t).2.1++items (peel d t).1) := by
    cases d with
    | false => simp only [peel,items,seq,List.map_append, Bool.false_eq_true,↓reduceIte]
    | true =>
      have flip := view_flip true t
      rw [seq,List.reverse_append,←view_flip,Bool.not_true] at flip
      simp only [peel,items,flip,List.map_append,↓reduceIte]
      cases (pop true t).1 <;> rfl
  refine ⟨eq,?_,fee⟩
  rw [eq]
  cases e : (pop d t).1 with
  | none =>
    have := (empty_ e).2.1
    simp [peel,e,this,items,view]
  | some b =>
    simp only [peel,e,Option.toList_some,List.map_singleton]
    split <;> rw [List.length_append,List.length_singleton] <;> omega

def center (l : Tower α 0) (fresh : List α) (r : Tower α 0) (a i : ℕ) (pivot : α) :
    Pieces α × ℕ :=
  let x := peel true l
  let y := peel false r
  let ys := x.2.1++fresh++y.2.1
  let j := i-(a-x.2.1.length)
  let left := append x.1 (ys.take j)
  let right := prepend (ys.drop (j-1)) y.1
  (⟨left.1,pivot,right.1⟩,x.2.2+y.2.2+left.2+right.2+3*ys.length+8)

theorem around {xs ys zs : List α} {pivot : α} (pos : xs.length < i)
    (end_ : i≤xs.length+ys.length) (hit : (xs++ys++zs)[i-1]?=some pivot) :
    (xs++ys++zs).take i=xs++ys.take (i-xs.length) ∧
      (xs++ys++zs)[i-1]?=some pivot ∧
      (xs++ys++zs).drop (i-1)=ys.drop (i-xs.length-1)++zs := by
  refine ⟨?_,hit,?_⟩
  · rw [List.append_assoc,List.take_append,List.take_of_length_le pos.le,List.take_append,
      show i-xs.length-ys.length=0 by omega,List.take_zero,List.append_nil]
  · rw [List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by omega : xs.length ≤ i-1),List.nil_append,
      List.drop_append_of_le_length (by omega)]
    congr 2
    omega

theorem center_spec {pivot : α}
    (hit : (items l++fresh++items r)[i-1]?=some pivot) (pos : 0 < i)
    (end_ : i≤(items l).length+fresh.length+(items r).length)
    (bounds : (items l).length ≤ i ∧ i≤(items l).length+fresh.length+1) :
    let z := center l fresh r (items l).length i pivot
    z.1.Valid (items l++fresh++items r) i ∧
    z.2+z.1.bank≤bank l+bank r+15*fresh.length+51 := by
  let x := peel true l
  let y := peel false r
  let ys := x.2.1++fresh++y.2.1
  let j := i-((items l).length-x.2.1.length)
  obtain ⟨left,length_,cost⟩ := peel_spec true l
  obtain ⟨right,length',fee⟩ := peel_spec false r
  change items l=items x.1++x.2.1 at left
  change items r=y.2.1++items y.1 at right
  have total : items l++fresh++items r=items x.1++ys++items y.1 := by
    simp only [left,right,ys,List.append_assoc]
  have before := congrArg List.length left
  have after := congrArg List.length right
  have size : ys.length=x.2.1.length+fresh.length+y.2.1.length := by
    simp only [ys,List.length_append]
  rw [List.length_append] at before after
  rw [total] at hit
  change x.2.1.length=_ at length_
  change y.2.1.length=_ at length'
  obtain ⟨le,eq,re⟩ := around (xs:=items x.1) (ys:=ys) (zs:=items y.1)
    (by omega : (items x.1).length < i) (by omega) hit
  have rank : i-(items x.1).length=j := by unfold j;omega
  rw [rank] at le re
  obtain ⟨lpart,lp⟩ := append_spec x.1 (ys.take j)
  obtain ⟨rpart,rp⟩ := prepend_spec (ys.drop (j-1)) y.1
  rw [List.length_take] at lp
  rw [List.length_drop] at rp
  refine ⟨?_,?_⟩
  · rw [total]
    exact ⟨lpart.trans le.symm,eq,rpart.trans re.symm⟩
  · change x.2.2+y.2.2+(append x.1 (ys.take j)).2+(prepend (ys.drop (j-1)) y.1).2+
        3*ys.length+8+(bank (append x.1 (ys.take j)).1+bank (prepend (ys.drop (j-1)) y.1).1)≤_
    change x.2.2+bank x.1≤_ at cost
    change y.2.2+bank y.1≤_ at fee
    omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction

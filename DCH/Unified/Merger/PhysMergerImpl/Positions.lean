module

public import DCH.Unified.Merger.PhysMergerImpl.Remap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

open MergerReplace.Search (atAddr model node)

theorem prior {α : Type} {ls bs rs : List α} {x : α} {i n t : ℕ}
    (left : ls.length = i) (size : bs.length = n) (keep : (single i n).kept t) :
    (ls ++ bs ++ rs)[t]? = (ls ++ x :: rs)[(single i n).old t]? := by
  change t < i ∨ i+n ≤ t at keep
  change _ = (ls ++ x :: rs)[if t < i then t else t-n+1]?
  rcases keep with lo|hi
  · rw [ite_eq_left lo,List.getElem?_append_left (by simp;omega),
      List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  rw [ite_eq_right (by omega),List.getElem?_append_right (by simp;omega),
    List.getElem?_append_right (by omega),List.length_append,
    show t-n+1-ls.length = t-(ls.length+bs.length)+1 by omega,List.getElem?_cons_succ]

theorem middle {α : Type} {ls bs rs : List α} {i n : ℕ}
    (left : ls.length = i) (size : n < bs.length) :
    (ls ++ bs ++ rs)[i+n]? = some bs[n] := by
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega),
    left,Nat.add_sub_cancel_left,List.getElem?_eq_getElem size]

variable {ls rs bs : List ℕ} {us vs : List TaggedPoint} {xs : List Point}
    {i v : ℕ} {tag : Tag} {x : TaggedPoint} {j : Links}

theorem correspondence (left : ls.length = i) (size : bs.length = xs.length)
    (before : us.length = i) (k : ℕ) (keep : (single i xs.length).kept k) :
    atAddr (ls ++ bs ++ rs) k = atAddr (ls ++ v :: rs) ((single i xs.length).old k) ∧
    ((model (us ++ xs.map (fun p => ⟨p,tag⟩) ++ vs)).node k).point =
      ((model (us ++ x :: vs)).node ((single i xs.length).old k)).point := by
  constructor
  · unfold atAddr
    rw [prior (x:=v) left size keep]
  change node _ k = node _ _
  unfold node
  rw [prior (x:=x) before (List.length_map (f:=fun p => TaggedPoint.mk p tag)) keep]

theorem aligns (left : ls.length = i) (size : bs.length = xs.length) (before : us.length = i) :
    Matches (atAddr (ls ++ bs ++ rs)) (model (us ++ xs.map (fun p => ⟨p,tag⟩) ++ vs))
      (relink i xs.length j) i tag xs bs := by
  intro n hn
  have hb : n < bs.length := by omega
  have ht : n < (xs.map (fun p => TaggedPoint.mk p tag)).length := by simpa using hn
  have fresh : ¬ (single i xs.length).kept (i+n) := by
    change ¬ (i+n < i ∨ i+xs.length ≤ i+n)
    omega
  refine ⟨?_,?_,by rw [relink,ite_eq_right fresh],by rw [relink,ite_eq_right fresh]⟩
  · rw [atAddr,middle left hb,List.getElem?_eq_getElem hb]
    rfl
  change node _ _ = _
  rw [node,middle before ht,List.getElem_map]
  rfl

end Link

end DCH.Unified.Merger.PhysMergerImpl

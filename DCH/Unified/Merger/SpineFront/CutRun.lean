module
public import DCH.Unified.Merger.SpineFront.RetireCut

import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext g : Heap} {s t : Machine} {D : Directory}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}

theorem CutStep.saved {gone : Finset Cut} (step : CutStep root x b gone s t owned ext g f)
    (sv : Saved (low s) h root l (ids rows) r) :
    Saved (low t) h root l (ids rows) r ∧ bank t = bank s := by
  have keep (i : Fin 124) (lo : 0 < i.val) (hi : i.val < 104) :
      (low t).reg i = (low s).reg i :=
    step.keep (Fin.castAdd 16 i) (fun e => lo.ne' (congrArg Fin.val e)) (.inl hi)
  refine ⟨⟨(keep 31 (by decide) (by decide)).trans sv.rootPtr,
    (keep 7 (by decide) (by decide)).trans sv.before,(keep 6 (by decide) (by decide)).trans sv.after,
    ?_⟩,?_⟩
  · rw [←sv.data]
    apply List.map_congr_left
    intro j _
    simp only [readSlot,keep (dst j) (by simp [dst]) (by simp [dst];omega),
      keep (west j) (by simp [west]) (by simp [west];omega),
      keep (east j) (by simp [east]) (by simp [east];omega)]
  funext i
  exact step.keep (Fin.natAdd 124 i) (fun e => by
    have n := congrArg Fin.val e;simp at n) (.inr (by simp;omega))

end DCH.Unified.Merger.SpineFront

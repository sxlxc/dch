module

public import DCH.Merger.SearchSpineInscribe
import Mathlib.Tactic

/-! The handle installation writes the prescribed ordered list
and leaves every other field alone. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {g : Store} {d e m : Point} {ps qs : List Point}


open PointerMachine Physical Physical.BridgeCode Physical.BridgeCode.CertificateDifference
open FingerTree.Code Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {heap : Storage} {pub : Point → EndRow} {ids : Markers}
  {names : List ℕ} {vis : List (Point × Ref)}

theorem puts_cons (out : Markers) (put : Puts b qs pub ids out) (q : Point) :
    Puts b (q::qs) pub ids (Function.update out (atGuard b q) (pub q).addr) := by
  intro p
  by_cases eq : p=q
  · subst p
    simp
  have ne : atGuard b p≠atGuard b q := fun same => eq (atGuard_inj same)
  simp only [Function.update_of_ne ne,put p,List.mem_cons,eq,false_or]

theorem inscribe_exact (order : ps.Pairwise fun x y => x.1<y.1)
    (jobs : qs.Pairwise fun x y => x.1<y.1) (sub : qs⊆ps)
    (rows : ∀q∈qs,Column heap ((pub q).addr,q.1)) :
    Puts b qs pub ids (inscribe heap ids (pointers b ps) (handles pub qs)).ret := by
  induction ps generalizing qs with
  | nil =>
    obtain rfl := List.subset_nil.mp sub
    intro p
    simp [inscribe,pointers,handles]
  | cons p ps ih =>
    cases qs with
    | nil =>
      intro q
      simp [inscribe,pointers,handles]
    | cons q qs =>
      have on := column_test (x:=p.1) (rows q List.mem_cons_self)
      have tail := (List.pairwise_cons.mp order).2
      change Puts b (q::qs) pub ids (inscribe heap ids ((p,atGuard b p)::pointers b ps)
        ((pub q).addr::handles pub qs)).ret
      rcases ordered_subset order jobs sub with ⟨eq,rfl,later⟩|⟨ne,later⟩
      · simp only [inscribe,TimeM.ret_bind,TimeM.ret_pure,on,decide_true,↓reduceIte]
        exact puts_cons _ (ih tail (List.pairwise_cons.mp jobs).2 later
          (fun _ m => rows _ (.tail _ m))) _
      · simp only [inscribe,TimeM.ret_bind,on,decide_eq_true_eq,ne,↓reduceIte]
        exact ih tail jobs later rows

theorem register_exact (line : Line a b ys) (valid : Valid g ys) (sub : xs⊆ys)
    (cut : Line d e xs) (wide : d.1<e.1)
    (jobs : qs.Pairwise fun x y => x.1<y.1) (inside : qs⊆stops d xs)
    (rows : ∀q∈qs,Column heap ((pub q).addr,q.1)) :
    let call := register g heap ids xs (handles pub qs)
    Puts b qs pub ids call.ret ∧ call.time≤26*xs.length+27 := by
  obtain ⟨pos,bill⟩ := addresses_exact line valid sub cut wide
  simp only [register,TimeM.ret_bind,TimeM.time_bind,pos,bill]
  refine ⟨inscribe_exact (ordered_stops cut) jobs inside rows,?_⟩
  have fees := inscribe_time (heap:=heap) (ids:=ids)
    (vis:=pointers b (stops d xs)) (names:=handles pub qs)
  simp only [pointers,stops,List.length_map,List.length_cons] at fees
  unfold pointers stops
  omega

end Spine
end DCH.Merger.ReversePatch

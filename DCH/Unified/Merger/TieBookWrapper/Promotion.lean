module
public import DCH.Unified.Merger.TieBookWrapper.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open PerturbCmp PosState Filter
variable {I : Inputs} {H : Finset Point} {p : Point} {side : Bool}

/-- A shared pivot always starts high on the left. A stable low flag is
possible only after the right occurrence has been removed. -/
theorem sharedLeader (flags : Tie.Flags I H) (left : p ∈ I.left) (right : p ∈ I.right) :
    Tie.leader I H p = false ∧ p ∉ H := by
  have high : p ∉ H := fun h => (flags.active p h).2.2 right
  exact ⟨by simp [Tie.leader,left,high],high⟩

private theorem identityEdit (legal : I.Legal) (vis : p ∈ I.visible) (right : p ∈ I.right) :
    LegalReplace I true p [p] := by
  have eq (xs : List Point) : splice p [p] xs = xs := by
    induction xs with
    | nil => rfl
    | cons q xs ih => by_cases h : q = p <;> simp [splice,h,ih]
  have fixed : I.replace true p [p] = I := by simp [Inputs.replace,Inputs.write,Inputs.side,eq]
  exact ⟨right,vis,fixed.symm ▸ legal,by rw [fixed]⟩

private theorem lower_ne {U : Finset Point} (C : Tie.Coding U) (mp : p ∈ U)
    (high : p ∉ H) (win : Tie.leader I H p = false) : C.top I H p ≠ C.lower p := by
  intro eq
  have a : Tie.key I H p ∈ Tie.pool U := Tie.mem_pool.mpr mp
  have b : (⟨p,.low⟩ : Tie.Mark) ∈ Tie.pool U := Tie.mem_pool.mpr mp
  have bad := C.injective a b eq
  simp [Tie.key,Tie.mark,win,high] at bad

/-- A flip lowers exactly one copy and the one returned address belongs
to the newly winning occurrence. No auxiliary twin address is needed. -/
theorem flipGeometry (legal : I.Legal) (flags : Tie.Flags I H) (vis : p ∈ I.visible)
    (left : p ∈ I.left) (right : p ∈ I.right) (win : Tie.leader I H p = side) :
    let K := Tie.prepare I H (!side) p
    Tie.leader I K p = (!side) ∧
    ∀ᶠ t in levels, ∃ q, TicketStep (painted t I H) side (winner t I H p) [q] (painted t I K) ∧
      winner t I H p ≠ q ∧ (painted t I H).report (painted t I K) = [winner t I K p] := by
  obtain ⟨owner,high⟩ := sharedLeader flags left right
  obtain rfl := win.symm.trans owner
  refine ⟨flags.target (show p ∈ I.side (!false) from right),?_⟩
  have edit := identityEdit legal vis right
  have sub := Finset.Subset.refl I.points
  filter_upwards [supported I.points] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  let f := Tie.guards t.1
  have ok := padFlags hs sub flags
  have mp := Tie.visible_point vis
  have top (K : Finset Point) : C.top (f.pad I) K p = winner t I K p := by
    simp only [Tie.Coding.top,winner,Function.comp_apply,Tie.key,padLeader hs mp,hc,f]
  have owned := (padLeader hs mp I H).trans owner
  have ne : Tie.leader (f.pad I) H p ≠ true := by rw [owned];decide
  have step := hs.edit sub (I:=I) (by
    exact fun _ m => by
      have same := (LegalReplace.singleton_of_mem legal edit List.mem_cons_self).2
      rwa [same] at m) edit
  have guard := Tie.guarded hs sub
  have valid := hs.legal sub legal
  have bound := Tie.confined f sub
  have call := C.lower_edit ok valid guard bound step ne
  have ret := C.promotion ok bound guard step ne
  have prep : Tie.prepare (f.pad I) H true p = Tie.prepare I H true p := by
    rw [Tie.prepare,padLeader hs mp,Tie.prepare]
  rw [prep,top H] at call
  rw [prep,top] at ret
  have diff := lower_ne C (bound (Tie.visible_point step.exposed)) high owned
  rw [top] at diff
  rw [painted_eq I H hc,painted_eq I _ hc]
  exact ⟨C.lower p,⟨C.legal bound valid _,call.1,call.2,C.gp bound valid _,C.gp bound valid _,
    C.disjoint bound _,C.disjoint bound _⟩,diff,ret⟩

end DCH.Unified.Merger.TieBookWrapper

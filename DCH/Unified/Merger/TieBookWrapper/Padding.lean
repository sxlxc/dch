module
public import DCH.Unified.Merger.TieBookWrapper.Interface
public import DCH.Unified.Merger.PosState.TicketGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open PerturbCmp PosState Filter
open CertRefine.PerturbBridge (evaluated paint)
variable {I : Inputs} {H U : Finset Point} {p : Point} {f : Rim.Frame}

theorem padSides (hs : f.Suitable U) (mp : p ∈ U) (I : Inputs) :
    (p ∈ (f.pad I).left ↔ p ∈ I.left) ∧ (p ∈ (f.pad I).right ↔ p ∈ I.right) := by
  obtain ⟨a,b⟩ := hs.a.fresh.absent mp
  have m := f.inner.ext _ mp
  obtain ⟨c,d⟩ := hs.b.fresh.absent m
  have n := f.gate.ext _ m
  obtain ⟨g,h⟩ := hs.c.fresh.absent n
  obtain ⟨i,j⟩ := hs.d.inner.fresh.absent n
  simp [Rim.Frame.pad,Rim.Frame.left,Rim.Frame.right,Rim.Ends.wrap,a,b,c,d,g,h,i,j]

theorem padFlags (hs : f.Suitable U) (sub : I.points ⊆ U) (ok : Tie.Flags I H) :
    Tie.Flags (f.pad I) H := by
  constructor
  intro q mq
  obtain ⟨l,v,r⟩ := ok.active q mq
  obtain ⟨a,b⟩ := padSides hs (sub (Tie.visible_point v)) I
  refine ⟨a.mpr l,?_,fun h => r (b.mp h)⟩
  rw [hs.visible sub]
  exact f.outer.member (f.gate.member (f.inner.member v))

theorem padLeader (hs : f.Suitable U) (mp : p ∈ U) (I : Inputs) (H : Finset Point) :
    Tie.leader (f.pad I) H p = Tie.leader I H p := by
  obtain ⟨l,r⟩ := padSides hs mp I
  simp only [Tie.leader,l,r]

theorem padPoints (hs : f.Suitable U) (mp : p ∈ U) (I : Inputs) :
    p ∈ (f.pad I).points ↔ p ∈ I.points := by
  obtain ⟨l,r⟩ := padSides hs mp I
  simp only [Inputs.points,Finset.mem_union,List.mem_toFinset,l,r]

structure Padded (I A : Inputs) : Prop where
  legal : A.Legal
  general : GeneralPosition A.points
  apart : Disjoint A.left.toFinset A.right.toFinset
  left : A.left.length = I.left.length + 4
  right : A.right.length = I.right.length + 4

theorem padded (legal : I.Legal) (H : Finset Point) :
    ∀ᶠ t in levels, Padded I (painted t I H) := by
  filter_upwards [supported I.points] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  have sub := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have valid := hs.legal (Finset.Subset.refl _) legal
  rw [painted_eq I H hc]
  obtain ⟨l,r⟩ := (Tie.guards t.1).length I
  exact ⟨C.legal sub valid H,C.gp sub valid H,C.disjoint sub H,
    (List.length_map ..).trans l,(List.length_map ..).trans r⟩

theorem initial (I : Inputs) : ∀ᶠ t in levels, painted t I ∅ = evaluated t I := by
  filter_upwards [supported I.points] with t sup
  obtain ⟨_,C,hc⟩ := sup
  rw [painted_eq I ∅ hc,paint t I C hc]

/-- Finite visible points have the winning tag even in the intermediate state.
Three visible guards on either end surround their images. -/
theorem paddedVisible (I : Inputs) (H : Finset Point) :
    ∀ᶠ t in levels, ∃ pre post : List Point, pre.length = 3 ∧ post.length = 3 ∧
      (painted t I H).visible = pre ++ I.visible.map (Tie.image t.2 ∘ Tie.key I H) ++ post := by
  filter_upwards [supported I.points] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  let f := Tie.guards t.1
  have sub := Finset.Subset.refl I.points
  let top := C.top (f.pad I) H
  have eq : I.visible.map top = I.visible.map (Tie.image t.2 ∘ Tie.key I H) := by
    apply List.map_congr_left
    intro q m
    simp only [top,Tie.Coding.top,Tie.key,Function.comp_apply,hc,
      padLeader hs (Tie.visible_point m) I H,f]
  refine ⟨[top f.outer.left,top f.gate.left,top f.inner.left],
    [top f.inner.right,top f.gate.right,top f.outer.right],rfl,rfl,?_⟩
  rw [painted_eq I H hc,C.visible (Tie.confined f sub) (Tie.guarded hs sub),hs.visible sub,← eq]
  simp [Rim.Frame.visible,Rim.Ends.wrap,top,f]

end DCH.Unified.Merger.TieBookWrapper

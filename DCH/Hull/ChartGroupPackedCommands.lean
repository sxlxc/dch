module

public import DCH.Hull.ChartGroupNativeEnqueue
public import DCH.Hull.ChartSlotPackedLeaf
import Mathlib.Tactic

/-! Preserve journal semantics under the six-field heap address map. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends Cell)
open Outer (Block)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {w z : Word} {H K : Rows 9} {g : Names} {event : Outer.Birth rep}
  {events : List (Outer.Birth rep)} {b : Block rep} {bs : List (Block rep)}


variable {ps : List Point} {cs : List Group.Native.Change}

theorem moved_stream (e : Embeds g ∅ H K) (data_ : Group.Native.Stream d H w ps) :
    Group.Native.Stream (directory g d) K (word g w) ps := by
  induction ps generalizing w with
  | nil => change w=.nil at data_;subst w;rfl
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,base,⟨b,raw,hx,hy⟩,tail⟩ := data_
    exact ⟨g i,_,rfl,e.localRow _ _ rd,congrArg (word g) base,
      ⟨_,e.localRow _ _ raw,congrArg (word g) hx,congrArg (word g) hy⟩,ih tail⟩

theorem moved_counted (e : Embeds g ∅ H K) (data_ : Group.Native.Counted d H w ps) :
    Group.Native.Counted (directory g d) K (word g w) ps := by
  obtain ⟨i,v,rfl,rd,src,n⟩ := data_
  exact ⟨g i,_,rfl,e.localRow _ _ rd,moved_stream e src,congrArg (word g) n⟩

theorem moved_commands (e : Embeds g ∅ H K) (data_ : Group.Native.Commands d H w cs) :
    Group.Native.Commands (directory g d) K (word g w) cs := by
  induction cs generalizing w with
  | nil => change w=.nil at data_;subst w;rfl
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,kind,retired,issued,tail⟩ := data_
    exact ⟨g i,_,rfl,e.localRow _ _ rd,congrArg (word g) kind,
      moved_stream e retired,moved_counted e issued,ih tail⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

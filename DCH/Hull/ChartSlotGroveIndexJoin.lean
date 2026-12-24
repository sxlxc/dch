module

public import DCH.Hull.ChartSlotGroveIndexJoined
import Mathlib.Tactic

/-! Initialize the complete indexed join, paying for both operands in the Join call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}



open Prepare.Operand.Index (Layout)

theorem Family.layout (old : Family hs ranks pool d H l node X) : Layout H node := by
  induction old with
  | tip live mem _ => exact .tip live.thread mem.bottom
  | branch _ _ _ fork left right _ _ anchors one two =>
    exact Prepare.Operand.Index.layout fork left.current.thread right.current.thread one two anchors.current

theorem Rooted.layout (old : Rooted hs ranks d H (.ptr node) l) : Layout H node := by
  obtain ⟨_,u,A,ptr,tree⟩ := old
  obtain rfl := Word.ptr.inj ptr
  exact tree.layout

namespace Prepare.Operand.Index

theorem join_runs (s : Store 16 9) (hs : Merger.Spec op rep φ C)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (lhs : Family hs ranks pool d s.heap l i A) (rhs : Family hs ranks pool d s.heap r j B)
    (first : s.reg 12=.ptr i) (second : s.reg 15=.ptr j) (balanced : l.weight=r.weight) :
    let z := (BlockState.primary hs).join l r
    ∃t child leaf root,
      join.Runs s t (134*z.time) (s.size+3*z.time) ∧
      Extends s.heap t.heap ∧ t.reg 13=.ptr root ∧ t.reg 12=.ptr child ∧ t.reg 15=.ptr leaf ∧
      Present z.ret ∧ Layout t.heap root ∧
      ∃Y,Family hs ranks pool d t.heap z.ret root Y := by
  obtain ⟨t,child,leaf,root,go,⟨q,links⟩,more,top,bottom,empty_,present,_⟩ :=
    create_runs hs s left right dis (lhs.current.rootAt rfl) (rhs.current.rootAt rfl) first second
  have family := lhs.combine rhs dis q links balanced
  exact ⟨t,child,leaf,root,go,more,top,bottom,empty_,present,family.layout,_,family⟩

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

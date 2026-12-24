module

public import DCH.Hull.ChartSlotGroveTrail
public import DCH.Hull.ChartSlotSoloCaller
public import DCH.Merger.Machine.RetireSource
import Mathlib.Tactic

/-! The final physical operand has one line, and comparing the operand headers selects the correct side. -/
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


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


theorem Family.line_leaf (tree : Family hs ranks ∅ d H l node X) (hx : x∈X)
    (last : Vertical H (d.base p) node x.addr 0) (seen : p∈l.lines) :
    l.lines={p} := by
  cases tree with
  | tip live mem _ =>
    symm;apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr seen
    · simpa only [Finset.card_singleton] using mem.small
  | branch _ _ _ fork _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,down⟩ := (fork.high _ hx).1
    cases last with
    | leaf _ _ bot => cases bot.end_.symm.trans down

theorem separate (A_ : At d H S i A) (B_ : At d H T j B) (outside : p∉T)
    (hx : x∈A) (pt : x.point=p) (base : Vertical H (d.base p) i x.addr 0) :
    i≠j := by
  intro eq;subst j
  cases base with
  | leaf here _ bot =>
    have same := Option.some.inj (bot.first.symm.trans (Wire.thread_head B_.thread))
    cases B with
    | nil => cases same
    | cons y ys =>
      have addr : x.addr=y.addr := Word.ptr.inj same
      obtain ⟨ptr,src⟩ := Merger.Physical.SourceSplice.Chain.hasPayload A_.thread.cells hx
      rw [addr] at ptr
      obtain ⟨arg,dst⟩ := Merger.Physical.SourceSplice.Chain.hasPayload B_.thread.cells List.mem_cons_self
      have fixed := Word.ptr.inj (Option.some.inj (arg.symm.trans ptr))
      exact Wire.other_source B_.hull outside _ List.mem_cons_self
        ((Merger.Physical.SourceSplice.base_same dst src fixed).trans pt)

namespace Layer
variable (v : Layer hs ranks d p H)

theorem children : SingletonEdit.Join.Children v.prior d v.leftBlock.lines v.rightBlock.lines
    v.leftNode v.rightNode v.leftCells v.rightCells :=
  ⟨v.lhs.current.hull,v.rhs.current.hull,v.lhs.current.thread,v.rhs.current.thread⟩

theorem single (base : Vertical v.prior (d.base p) v.nodeOf v.z.addr 0) :
    (if v.side then v.rightBlock.lines else v.leftBlock.lines)={p} := by
  have eq := v.selected_tree.line_leaf v.selected base v.selected_point
  unfold chosen at eq
  split_ifs at eq ⊢ <;> exact eq

theorem other_side : p∉(if v.side then v.leftBlock.lines else v.rightBlock.lines) := by
  have no := v.outside
  unfold other at no
  split_ifs at no ⊢ <;> exact no

theorem solo (base : Vertical v.prior (d.base p) v.nodeOf v.z.addr 0) :
    Wire.Solo v.prior d v.leftCells v.rightCells v.leftNode v.rightNode p v.side := by
  constructor
  · have chosen := v.selected
    have no := v.other_side
    unfold nodeOf at base
    cases h : v.side <;> rw [h] at chosen no base
    · exact separate v.lhs.current v.rhs.current no chosen v.pz base
    · exact (separate v.rhs.current v.lhs.current no chosen v.pz base).symm
  · intro k y hy pt
    by_cases same : k=v.side
    · subst k
      have nd : ((Wire.pair v.leftCells v.rightCells v.side).map Cell.point).Nodup := by
        rw [v.selected_tree.current.hull.points]
        exact (upperChain_increasing _).imp (fun a eq => a.ne (congrArg Prod.fst eq))
      have eq := List.inj_on_of_nodup_map nd hy v.selected (pt.trans v.pz.symm)
      subst y
      exact ⟨rfl,base⟩
    · have opp : k=(!v.side) := (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ same
      rw [opp] at hy
      exact (Wire.other_source (SingletonEdit.Join.peer v.children v.side).1 v.other_side _ hy pt).elim

end Layer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

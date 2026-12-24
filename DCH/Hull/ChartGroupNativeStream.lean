module

public import DCH.Hull.ChartGroupNativeTagged
import Mathlib.Tactic

/-! Read the physical head of a represented root. Its entire stream is in upper-chain order. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

/-- The directory pointer is carried through each copy. The client may
reuse both coordinates and the address of this point. -/
def Located (d : JoinDelete.Physical.Directory) (H : Rows 9) (p : Point) :=
  ∃v,H.lookup (d.base p)=some v ∧ v 0=.scalar p.1 ∧ v 1=.scalar p.2

def Stream (d : JoinDelete.Physical.Directory) (H : Rows 9) : Word → List Point → Prop
  | w,[] => w=.nil
  | w,p::ps =>
    ∃i v,w=.ptr i ∧ H.lookup i=some v ∧ v 0=.ptr (d.base p) ∧ Located d H p ∧ Stream d H (v 1) ps

theorem Located.more (q : Located d H pt) (ext : Extends H J) : Located d J pt := by
  obtain ⟨v,rd,h⟩ := q
  exact ⟨v,ext _ _ rd,h⟩

theorem Stream.more (q : Stream d H w ps) (ext : Extends H J) : Stream d J w ps := by
  induction ps generalizing w with
  | nil => exact q
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,base,pt,tail⟩ := q
    exact ⟨i,v,rfl,ext _ _ rd,base,pt.more ext,ih tail⟩

theorem stream_of {xs : List Merger.Physical.Cell} (linked : Chain H 1 xs) (directory : ∀x∈xs,x.base=d.base x.point) :
    Stream d H (head xs) (xs.map Merger.Physical.Cell.point) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,hit,base,next,⟨row,rd,coords⟩,tail⟩ := linked
    have eq := directory _ (.head _)
    rw [eq] at base rd
    exact ⟨_,_,rfl,hit,base,⟨row,rd,coords⟩,next.symm ▸ ih tail (fun _ m => directory _ (.tail _ m))⟩

theorem PointsTo.stream (q : PointsTo d H w l) :
    ∃i v,w=.ptr i ∧ H.lookup i=some v ∧ Stream d H (v 1) (UpperChain l.lines) := by
  obtain ⟨_,⟨root⟩⟩ := q
  have fwd : FingerTree.Code.read H root.node 1=some (head root.cells) := by
    have at_ := root.thread.forward.1
    refine at_.trans ?_
    cases root.cells <;> rfl
  obtain ⟨v,hit,eq⟩ := Option.map_eq_some_iff.mp fwd
  refine ⟨_,_,root.handle,hit,?_⟩
  change v 1=head root.cells at eq
  rw [eq,←root.hull.points]
  exact stream_of root.hull.chain root.hull.handles

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

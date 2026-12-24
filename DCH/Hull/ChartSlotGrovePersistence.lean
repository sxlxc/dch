module

public import DCH.Hull.ChartSlotGroveForeign
public import DCH.Hull.ChartSlotGroveCoordinates
import Mathlib.Tactic

/-! Disjoint ownership gives an exact frame after both bottom calls at every depth of the descent. -/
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


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open Merger.Physical.SharedHandle.Retained (read_live)
open JoinDelete.Physical.JoinFork (extends_mem)

theorem Reached.enclosed (path : Reached hs ranks d p K H node x n J w e S) :
    Extends e.heap H := by
  induction path with
  | halt => exact Extends.refl _
  | push v _ _ _ _ _ ih => exact ih.trans v.pair.extends_

theorem Reached.keys (path : Reached hs ranks d p K H node x n J w e S) :
    K.keys=J.keys := by
  induction path with
  | halt => rfl
  | push v _ _ _ _ _ ih => rw [ih,Layer.stack,set_keys,set_keys]

theorem Reached.off (path : Reached hs ranks d p K H node x n J w e S)
    (off : i∉H.keys) : K.lookup i=J.lookup i := by
  induction path with
  | halt => rfl
  | @push H J _ _ _ v _ _ _ _ _ ih =>
    rw [ih (fun h => off (extends_mem v.pair.extends_ h))]
    have away (a) (ha : a∈H.keys) (Z : Rows 9) (word : Word) :
        (setField Z a 4 word).lookup i=Z.lookup i := by
      unfold setField
      split
      · rfl
      · exact Finmap.lookup_insert_of_ne _ (fun eq => off (eq.symm ▸ ha))
    rw [Layer.stack,away _ (read_live v.mid_level.level),away _ (read_live v.top_level.level)]

theorem Reached.fixed (path : Reached hs ranks d p K H node x n J w e S) (i : ℕ)
    (f : Fin 9) (ne : f≠4) : FingerTree.Code.read K i f=FingerTree.Code.read J i f := by
  induction path with
  | halt => rfl
  | push v _ more _ _ _ ih =>
    rw [ih,Layer.stack,Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ (.inr ne),
      Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ (.inr ne)]

theorem Reached.persist (path : Reached hs ranks d p K H node x n J w e S)
    (done_ : e.Complete s t L) (hi : i∈J.keys) (off : i∉H.keys) :
    L.lookup i=J.lookup i := by
  have outside := fun h => off (extends_mem path.enclosed h)
  exact (done_.fresh e (path.keys.symm ▸ hi) outside).trans (path.off off)

theorem Reached.coordinates (path : Reached hs ranks d p K H node x n J w e S)
    (done_ : e.Complete s t L) {c : Merger.Physical.Cell} (base_ : Merger.Physical.Base J c) :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read L c.base f=FingerTree.Code.read J c.base f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := done_.result.path.records
  have before : ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read K c.base f=FingerTree.Code.read J c.base f :=
    fun f hf => path.fixed _ _ (by omega)
  have after_ := snd.coord e.scene.other_side (Merger.Physical.SharedHandle.base_copy base_ before)
  exact fun f hf => (after_ f hf).trans (before f hf)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

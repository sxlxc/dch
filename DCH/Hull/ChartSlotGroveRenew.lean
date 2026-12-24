module

public import DCH.Hull.ChartSlotGroveClimb
import Mathlib.Tactic

/-! Earlier return links remain valid when a lower call writes only its own rows and preserves shared point coordinates. -/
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

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

open Merger.Physical (Base)
open Merger.Physical.SharedHandle (base_copy)
open JoinDelete.Physical.JoinFork (extends_mem)

theorem Dormant.renew (top : Dormant v L w)
    (private_ : ∀i∈L.keys,i∈v.pair.issued.ownedRows → D.lookup i=L.lookup i)
    (coords : ∀c,Base L c → Base D c) : Dormant v D w := by
  have field {i : ℕ} {f : Fin 9} {a : Word} (own : i∈v.pair.issued.ownedRows)
      (hit : FingerTree.Code.read L i f=some a) : FingerTree.Code.read D i f=some a := by
    obtain ⟨row,rd,eq⟩ := Option.map_eq_some_iff.mp hit
    exact Option.map_eq_some_iff.mpr ⟨_,(private_ _ (Finmap.mem_of_lookup_eq_some rd) own).trans rd,eq⟩
  refine ⟨field (v.pair.upper (List.mem_map_of_mem v.top)) top.back,
    field (v.pair.lower (List.mem_map_of_mem v.middle)) top.next_,?_,?_⟩
  · intro i hi f ok
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (v.pair.owned_live i hi)
    rw [show FingerTree.Code.read H i f=some (row f) from Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩]
    exact field hi ((top.records _ hi f ok).trans (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩))
  · intro c base f ok
    obtain ⟨r,lk,x,y⟩ := coords c (base_copy base (top.coord c base))
    obtain ⟨a,rd,b,h⟩ := base
    rcases ok with rfl|rfl <;> simp [FingerTree.Code.read,lk,rd,x,y,b,h]

theorem Stack.enclosed (path : Stack hs ranks d p L H node x w S K j z back T n) :
    Extends K H := by
  induction path with
  | done => exact Extends.refl _
  | push v _ _ ih => exact ih.trans v.pair.extends_

theorem Stack.renew (path : Stack hs ranks d p L H node x w S K j z back T n)
    (outside : ∀i∈L.keys,i∉K.keys → D.lookup i=L.lookup i)
    (coords : ∀c,Base L c → Base D c) :
    Stack hs ranks d p D H node x w S K j z back T n := by
  induction path with
  | done => exact .done
  | push v top tail ih =>
    refine .push v (top.renew ?_ coords) (ih outside)
    exact fun i hi own => outside i hi fun mem =>
      v.pair.fresh_ _ own (extends_mem tail.enclosed mem)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

module

public import DCH.Hull.ChartSlotGroveReturns
import Mathlib.Tactic

/-! Read the actual return stack and lower merger thread, including after allocation of a fresh packet. -/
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


variable {v : Layer hs ranks d p H}

theorem Dormant.grow (pending : Dormant v L w) (same : ∀i∈L.keys,K.lookup i=L.lookup i) :
    Dormant v K w := by
  have field {i : ℕ} {f : Fin 9} {a : Word}
      (hit : FingerTree.Code.read L i f=some a) : FingerTree.Code.read K i f=some a := by
    obtain ⟨row,rd,eq⟩ := Option.map_eq_some_iff.mp hit
    exact Option.map_eq_some_iff.mpr ⟨_,(same _ (Finmap.mem_of_lookup_eq_some rd)).trans rd,eq⟩
  refine ⟨field pending.back,field pending.next_,?_,?_⟩
  · intro i hi f ok
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (v.pair.owned_live i hi)
    rw [show FingerTree.Code.read H i f=some (row f) from Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩]
    exact field ((pending.records _ hi f ok).trans (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩))
  · intro c base f ok
    have saved := pending.coord c base f ok
    obtain ⟨row,rd,_⟩ := base
    rw [show FingerTree.Code.read H c.base f=some (row f) from Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩]
    exact field ((saved).trans
      (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩))

theorem Dormant.forward (pending : Dormant v L w) :
    JoinDelete.Physical.ReplyCopy.Parent L v.y.addr v.x.addr v.child w
      (Merger.Physical.head v.pair.fork.lower) := by
  refine ⟨(pending.records _ (v.pair.lower (List.mem_map_of_mem v.middle)) 2
    (.inl (by decide))).trans v.mid_level.level,?_,pending.next_,pending.back⟩
  refine (pending.records _ (v.pair.header (by simp)) 1 (.inl (by decide))).trans
    (v.pair.lowerLevel.level.forward.1.trans (congrArg some ?_))
  cases v.pair.fork.lower <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

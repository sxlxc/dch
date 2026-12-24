module

public import DCH.Hull.ChartSlotPeelAnswerReady
public import DCH.Hull.ChartSlotPeelCrop
public import DCH.JoinDelete.ExtractorRouteSignalled
import Mathlib.Tactic

/-! Preserve a designated subheap across base edits, manager allocation and slot publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}


open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}

open Arena (clearedRows clearedRows_lookup clearedRows_keys)
open Merger.Physical.SharedHandle (base_copy)
variable {front back : Site}

theorem Meta.extend_ (ext : Extends G H) : Meta G H := by
  refine ⟨fun _ h => extends_mem ext h,?_,?_⟩
  · rintro y ⟨v,rd,h,k⟩
    exact ⟨_,ext _ _ rd,h,k⟩
  intro i hi _
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
  exact (ext _ _ rd).trans rd.symm

theorem Meta.nonbase (left : Meta G H) (hi : i∈G.keys)
    (off : ∀x : Cell,x.base=i → ¬Base G x) :
    ∀x : Cell,x.base=i → ¬Base H x := by
  rintro x rfl ⟨v,rd,h,k⟩
  rw [left.same _ hi off] at rd
  exact off _ rfl ⟨_,rd,h,k⟩

theorem Meta.trans (left : Meta G H) (right : Meta H K) : Meta G K :=
  ⟨left.keys.trans right.keys,fun x h => right.point _ (left.point x h),
    fun i hi off => (right.same _ (left.keys hi) (left.nonbase hi off)).trans (left.same i hi off)⟩

theorem Meta.keep (left : Meta G H) (old : ∀i∈G.keys,K.lookup i=H.lookup i) : Meta G K := by
  refine ⟨?_,?_,fun i hi off => (old _ hi).trans (left.same _ hi off)⟩
  · intro i hi
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (left.keys hi)
    exact Finmap.mem_of_lookup_eq_some ((old _ hi).trans rd)
  intro x base
  obtain ⟨v,rd,h,k⟩ := left.point _ base
  exact ⟨_,(old _ (Finmap.mem_of_lookup_eq_some base.choose_spec.1)).trans rd,h,k⟩

def ClearSlots (G : Rows 9) (slots : Point → List ℕ) :=
  ∀p,∀i∈slots p,i∉G.keys

theorem ClearSlots.grow (old : ClearSlots G slots) (fresh : ∀y∈Y,y.addr∉G.keys) :
    ClearSlots G (added slots Y) := by
  intro q i hi
  unfold added at hi
  split at hi
  · rename_i has
    rcases List.mem_cons.mp hi with rfl|later
    · exact fresh _ (Classical.choose_spec has).1
    exact old _ _ later
  exact old _ _ hi

theorem Meta.batch (left : Meta G H) (step : BatchFrame H K slots Y)
    (slotsClear : ClearSlots G slots) (fresh : ∀y∈Y,y.addr∉G.keys)
    (bases : ∀y∈Y,Base H y) : Meta G K := by
  refine ⟨by rw [step.keys];exact left.keys,?_,?_⟩
  · intro x base
    apply base_copy (left.point _ base)
    intro f hf
    exact step.fields _ _ (by omega) (by omega) (by omega)

  intro i hi off
  have untouched (y) (hy : y∈Y) : i∉region slots y := by
    intro hit
    rcases List.mem_cons.mp hit with rfl|last_
    · exact fresh _ hy hi
    rcases List.mem_cons.mp last_ with rfl|in_
    · exact left.nonbase hi off y rfl (bases _ hy)
    exact slotsClear _ _ in_ hi
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
  rw [rd]
  exact lookup_of_fields fun f =>
    (step.outside _ untouched f).trans (Option.map_eq_some_iff.mpr
      ⟨_,(left.same _ hi off).trans rd,rfl⟩)

structure Shelter (G H : Rows 9) (x : Site) (owner : ℕ) (Y : List Cell)
    (slots : Point → List ℕ) : Prop where
  shared : G.keys⊆H.keys
  keeps : Meta G x.heap
  separate : ∀i∈owner::Y.map Cell.addr,i∉G.keys
  slots_ : ClearSlots G slots

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

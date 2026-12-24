module

public import DCH.Hull.ChartSlotPeelCopy
import Mathlib.Tactic

/-! The dormant extraction tape and its coordinates survive a complete recursive erase. -/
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

theorem dormant_row (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (closed : Lift.Closed H) (old : Dormant H i)
    {f : Fin 9} (ne : f≠6) (rd : FingerTree.Code.read H i f=some w) :
    FingerTree.Code.read J i f=some w := by
  obtain ⟨_,_,_,path,more,_⟩ := delivery.stage
  obtain ⟨_,_,_,_,_,_,bottom,sent,_,_⟩ := path.path
  obtain ⟨_,_,walk,g,image,fixed⟩ := sent.trace
  have clean := walk.sound (Prepare.Sound.initial bottom)
  have held (i) (hi : i∈H.keys) := fixed i (bottom.keys hi)
  have live := read_live rd
  have seen := (clean.stay i live (fun q _ => old.passive q) f (.inl ne)).trans rd
  have here := Lift.renamed_read image seen
  have eq : HeapFrame.word g w=w := by
    cases w with
    | ptr a =>
      obtain ⟨r,lk,at_⟩ := Option.map_eq_some_iff.mp rd
      rw [HeapFrame.word,held _ (closed _ _ lk f _ at_)]
    | _ => rfl
  rw [held _ live,eq] at here
  exact Extends.read more here

theorem base_row (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (base : Base H y) : Base J y := by
  obtain ⟨_,_,_,path,more,_⟩ := delivery.stage
  obtain ⟨_,_,_,_,_,_,bottom,sent,_,_⟩ := path.path
  obtain ⟨_,_,walk,g,image,fixed⟩ := sent.trace
  have clean := walk.sound (Prepare.Sound.initial bottom)
  have held (i) (hi : i∈H.keys) := fixed i (bottom.keys hi)
  obtain ⟨r,rd,a,b⟩ := clean.point y base
  have renamed := image.localRow _ _ rd
  rw [held _ (Finmap.mem_of_lookup_eq_some base.choose_spec.1)] at renamed
  refine ⟨_,more _ _ renamed,?_,?_⟩
  · rw [row_apply,a];rfl
  rw [row_apply,b];rfl

theorem Copy.keep (tape : Copy H P Q) (closed : Lift.Closed H)
    (issued : Shipment hs ranks d p H node x S n s t J xs work) : Copy J P Q := by
  induction tape with
  | nil => exact .nil
  | cons row edge tail_ base _ ih =>
    exact .cons ⟨row.point,row.base,dormant_row issued closed row.guard_ (by decide) row.guard_,dormant_row issued closed row.guard_ (by decide) row.ref⟩
      (dormant_row issued closed row.guard_ (by decide) edge) (dormant_row issued closed row.guard_ (by decide) tail_) (base_row issued base) ih

/-- Every nonvertical field in a dormant row survives repeated repairs. -/
def Retained (H J : Rows 9) :=
  ∀{i},Dormant H i → ∀{f : Fin 9},f≠6 → ∀{w},
    FingerTree.Code.read H i f=some w → FingerTree.Code.read J i f=some w

theorem Retained.trans (a : Retained H J) (b : Retained J K) : Retained H K :=
  by intro i h f ne w rd;exact b (a h (by decide) h) ne (a h ne rd)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

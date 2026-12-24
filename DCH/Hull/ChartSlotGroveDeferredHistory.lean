module

public import DCH.Hull.ChartSlotGroveDeferredDrop
import Mathlib.Tactic

/-! The physical cleanup log records every recursive root erasure. Distinct tombstones pay once each. Internal work and new heap cells are counted at every visited merger. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

inductive History (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (L : Finset Point) :
    Rows 9 → Rows 9 → Finset Point → Finset Point → List Bill → Prop where
  | nil {H : Rows 9} {S : Finset Point} : History hs ranks d node L H H S S []
  | erase {b : Bill} {H J K : Rows 9} {T : Finset Point} {bs : List Bill} (del : Issued hs ranks d node H J b)
      (marked : b.point∉L) (hit : b.point∈b.source)
      (tail : History hs ranks d node L J K (b.source.erase b.point) T bs) :
      History hs ranks d node L H K b.source T (b::bs)

def Bill.charge (b : Bill) := b.time+48
def Bill.reply (b : Bill) := (packet b.source b.point).length
def Bill.reserve (b : Bill) := 7000*JoinDelete.ReplyPath.remaining b.point b.sets+
  13944*b.reply
def Bill.credit (b : Bill) := prepaid b.source b.sets+344

variable {b : Bill} {bs : List Bill}

theorem Issued.cost (go : Issued hs ranks d node H J b) :
    b.charge+b.reserve≤b.credit := by
  obtain ⟨_,_,_,_,delivery,_⟩ := go.issued
  have h := delivery.bound.2.2
  unfold Bill.charge Bill.reserve Bill.reply Bill.credit
  omega

theorem History.invoice (trace_ : History hs ranks d node L H J S T bs) :
    (bs.map Bill.charge).sum+(bs.map Bill.reserve).sum≤(bs.map Bill.credit).sum := by
  induction trace_ with
  | nil => simp
  | erase del _ _ _ ih =>
    have h := del.cost
    simp only [List.map_cons,List.sum_cons]
    omega

theorem History.other (trace_ : History hs ranks d node L H J S T bs)
    (tree : Family hs ranks ∅ d H l i A) (dis : Disjoint l.lines S) :
    Family hs ranks ∅ d J l i A := by
  induction trace_ with
  | nil => exact tree
  | erase del _ _ _ ih =>
    obtain ⟨_,_,_,_,delivery,_⟩ := del.issued
    exact ih (delivery.other_family tree dis) (dis.mono_right (Finset.erase_subset ..))

theorem History.tally (trace_ : History hs ranks d node L H J S T bs) :
    T⊆S ∧ T ∩ L=S ∩ L ∧ (T \ L).card+bs.length=(S \ L).card := by
  induction trace_ with
  | nil => exact ⟨Finset.Subset.refl _,rfl,by simp⟩
  | @erase b _ _ _ _ _ _ marked hit _ ih =>
    refine ⟨ih.1.trans (Finset.erase_subset ..),ih.2.1.trans ?_,?_⟩
    · ext q;simp only [Finset.mem_inter,Finset.mem_erase];grind
    · have eq : (b.source.erase b.point \ L)=(b.source \ L).erase b.point := by
        ext q;simp only [Finset.mem_sdiff,Finset.mem_erase];tauto
      have count := ih.2.2
      rw [eq] at count
      have small := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hit,marked⟩)
      rw [List.length_cons]
      omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup

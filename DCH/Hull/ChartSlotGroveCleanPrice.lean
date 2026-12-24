module

public import DCH.Hull.ChartSlotGroveDeferredInvoice
public import DCH.Hull.ChartSlotGroveLiftBudget
import Mathlib.Tactic

/-! Bound the total cost and new rows by the number of distinct removals and the historical weight. -/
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
  {A B X Y P Q R : List Merger.Physical.Cell} {S T L : Finset Point} {p : Point} {x y z : Merger.Physical.Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

open Merger.Physical (Extends)
open Epoch.Group Group.Native
open Prepare.Operand.Index (From same_cells)
open Upward (External)
variable {b : Bill} {bs : List Bill}


/-- One descent to a leaf, including all local replacements on the way back. -/
def perPath (n : ℕ) := 58744*(n*(Nat.log 2 n+1))+344
def pathRows (n : ℕ) := 14*(n*Nat.log 2 n)+2*n

theorem packet_size (S : Finset Point) (p : Point) : (packet S p).length≤S.card :=
  (List.length_filter_le _ _).trans
    ((ChainTree.chain_size (S.erase p)).trans (Finset.card_le_card (Finset.erase_subset ..)))

theorem Issued.limits (del : Issued hs ranks d node H J b)
    (depth : 2^b.sets.length≤n) (size : b.source.card≤n) :
    b.credit≤perPath n ∧ b.space≤pathRows n := by
  obtain ⟨_,_,_,_,shipment,_⟩ := del.issued
  have log := Nat.le_log_of_pow_le (by decide : 1<2) depth
  obtain ⟨amount,length⟩ := Upward.bounded log shipment.bound.2.1
  exact ⟨Nat.add_le_add_right (amount.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ size))) _,Nat.add_le_add
    (Nat.mul_le_mul_left 14 (length.trans (Nat.mul_le_mul_right _ size)))
    (Nat.mul_le_mul_left 2 ((packet_size _ _).trans size))⟩

theorem History.limits (trace_ : History hs ranks d node L H J S T bs)
    (depth : ∀q∈bs,2^q.sets.length≤n) (size : S.card≤n) :
    (bs.map Bill.credit).sum≤bs.length*perPath n ∧
    (bs.map Bill.space).sum≤bs.length*pathRows n := by
  induction trace_ with
  | nil => simp
  | @erase b _ _ _ _ bs del _ _ _ ih =>
    obtain ⟨amount,rows⟩ := del.limits (depth _ List.mem_cons_self) size
    obtain ⟨cost,room⟩ := ih (fun q h => depth _ (List.mem_cons_of_mem _ h))
      ((Finset.card_le_card (Finset.erase_subset ..)).trans size)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def Limited (b : Bill) (bs : List Bill) (n : ℕ) :=
  ((b::bs).map Bill.credit).sum≤(bs.length+1)*perPath n ∧
    ((b::bs).map Bill.space).sum≤(bs.length+1)*pathRows n

theorem Fulfilled.limits (run : Fulfilled hs ranks d node p L s H X l t J r b bs)
    (cap : l.weight≤n) : Limited b bs n := by
  obtain ⟨_,_,first,rest,_⟩ := run.trace
  have depth : ∀q∈b::bs,2^q.sets.length≤n := fun q h => (run.depths q h).le.trans cap
  have size : l.lines.card≤n := l.fit.trans cap
  obtain ⟨amount,rows⟩ := first.limits (depth b List.mem_cons_self) (by rw [run.input];exact size)
  obtain ⟨cost,room⟩ := rest.limits (fun q h => depth _ (List.mem_cons_of_mem _ h))
    ((Finset.card_le_card (Finset.erase_subset ..)).trans size)
  simp only [Limited,List.map_cons,List.sum_cons,Nat.succ_mul]
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup

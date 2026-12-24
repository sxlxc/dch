module

public import DCH.Hull.ChartSlotCompanionPrimary
public import DCH.JoinDelete.ExtractorPromoteReturn
import Mathlib.Tactic

/-! Convert a lower hull into a promotion leaf. The pass visits each occurrence once, retaining all point addresses and horizontal threads. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

variable {left right : Block rel} {Y : List Cell}

open Grove.Upward (Shipment roundPacket reports prepaid)
open JoinDelete.ReplyPath (remaining)


variable {dst_ : Driver}

variable {obj : Bearing hs ranks d K out root}
  {deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root}

open Paper.Refresh (LowerTree)
open Lift.Companion (launch)
variable {target : Driver} {used : ℕ} {end_ : ExtractorMove.Mem}
local notation "halo" => native (fetch dst_) heap
local notation "delta" => Grove.packet out.lines p


namespace Flat

open Paper.Refresh (Promote.Leaf Promote.Stacks)
open Merger.Physical.SourceSplice (Chain.hasPayload build_chain chain_fields)
open Merger.Physical (Base)
variable {z : Cell} {f₀ : Fin 9}

def Links (J : Rows 9) (x : Cell) : Prop :=
  FingerTree.Code.read J x.addr 4=some .nil ∧
  FingerTree.Code.read J x.addr 5=some .nil ∧
  FingerTree.Code.read J x.base 3=some .nil ∧
  FingerTree.Code.read J x.base 5=some (.ptr x.addr) ∧
  FingerTree.Code.read J x.base 6=some (.ptr x.addr)

def Away (i : ℕ) (f : Fin 9) (x : Cell) :=
  (i=x.addr → f≠4 ∧ f≠5) ∧ (i=x.base → f≠3 ∧ f≠5 ∧ f≠6)

structure Update (X : List Cell) (H J : Rows 9) : Prop where
  keys : J.keys=H.keys
  same : ∀i f,(∀x∈X,Away i f x) →
    FingerTree.Code.read J i f=FingerTree.Code.read H i f
  links : ∀x∈X,Links J x

theorem Update.horizontal (upd : Update X H J)
    (i : ℕ) (f : Fin 9) (small : f≤2 ∨ f=8) :
    FingerTree.Code.read J i f=FingerTree.Code.read H i f :=
  upd.same i f (fun _ _ => by unfold Away;omega)

theorem Update.chain (upd : Update X H J) (ch : Merger.Physical.Chain H 1 Y) :
    Merger.Physical.Chain J 1 Y := by
  apply build_chain _ ((chain_fields ch).copy (fun i _ => upd.horizontal i 1 (by decide)))
  intro c h
  obtain ⟨ptr,cell⟩ := Chain.hasPayload ch h
  exact ⟨(upd.horizontal _ _ (by decide)).trans ptr,
    Merger.Physical.SharedHandle.base_copy cell (fun f hf => upd.horizontal _ f (by omega))⟩

theorem Update.thread (upd : Update X H J) (th : Thread H node Y) : Thread J node Y :=
  ⟨th.forward.copy (fun i _ => upd.horizontal i 1 (by decide)),
    th.backward.copy (fun i _ => upd.horizontal i 8 (by decide)),th.unique,upd.chain th.cells⟩

theorem no_base (ch : Merger.Physical.Chain H 1 X) (hx : x∈X) (hy : y∈X) :
    x.addr≠y.base := by
  have eq := (Chain.hasPayload ch hx).1
  obtain ⟨v,rd,a,_⟩ := (Chain.hasPayload ch hy).2
  intro same
  rw [same,FingerTree.Code.read,rd,Option.map_some,a] at eq
  cases eq

theorem no_share (ch : Merger.Physical.Chain H 1 X)
    (hx : x∈X) (hy : y∈X) (ne : x.point≠y.point) : x.base≠y.base := by
  obtain ⟨v,rd,a,b⟩ := (Chain.hasPayload ch hx).2
  obtain ⟨r,lk,c,d⟩ := (Chain.hasPayload ch hy).2

  intro same
  rw [same,lk] at rd
  cases Option.some.inj rd
  exact ne (Prod.ext (Word.scalar.inj (a.symm.trans c)) (Word.scalar.inj (b.symm.trans d)))

theorem Update.merge (one : Update [x] H J) (rest : Update X J L)
    (ch : Merger.Physical.Chain H 1 (x::X))
    (off : x.addr∉X.map Cell.addr) (uniq : x.point∉X.map Cell.point) :
    Update (x::X) H L := by
  refine ⟨rest.keys.trans one.keys,?_,?_⟩
  · intro i f good
    exact (rest.same i f (fun y hy => good y (.tail _ hy))).trans
      (one.same i f (by simpa using good x List.mem_cons_self))
  intro c hc
  rcases List.mem_cons.mp hc with eq|h
  · subst c
    have independent (y) (hy : y∈X) (i f) (hit : i=x.addr ∨ i=x.base) : Away i f y := by
      have h := List.mem_cons_of_mem x hy
      have ne : x.addr≠y.addr := fun eq => off (eq.symm ▸ List.mem_map_of_mem hy)
      have base : x.base≠y.base := no_share ch List.mem_cons_self h
        (fun eq => uniq (eq.symm ▸ List.mem_map_of_mem hy))
      have a := no_base ch List.mem_cons_self h
      have b := (no_base ch h List.mem_cons_self).symm
      unfold Away
      grind

    have addr (f) := rest.same x.addr f (fun y h => independent y h _ _ (.inl rfl))
    have base (f) := rest.same x.base f (fun y h => independent y h _ _ (.inr rfl))
    simp only [Links,addr,base]
    exact one.links x List.mem_cons_self
  exact rest.links c h

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted

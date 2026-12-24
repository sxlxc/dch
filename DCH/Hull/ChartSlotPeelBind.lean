module

public import DCH.Hull.ChartSlotPeelMetaTree
import Mathlib.Tactic

/-! Bind each promoted point to its new owner and leaf occurrence. -/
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
namespace Bind

def Pin (H : Rows 9) (owner : ℕ) (x : Cell) :=
  FingerTree.Code.read H x.base 2=some (.ptr owner) ∧
  FingerTree.Code.read H x.base 6=some (.ptr x.addr)

structure Change (X : List Cell) (owner : ℕ) (H K : Rows 9) : Prop where
  keys : K.keys=H.keys
  same : ∀i f,(i∉X.map Cell.base ∨ (f≠2 ∧ f≠6)) →
    FingerTree.Code.read K i f=FingerTree.Code.read H i f
  links : ∀x∈X,Pin K owner x

theorem Change.chain (out : Change X owner H K) (ch : Merger.Physical.Chain H 1 Y) :
    Merger.Physical.Chain K 1 Y := by
  apply build_chain _ ((chain_fields ch).copy (fun i _ => out.same i 1 (.inr (by decide))))
  intro c h
  obtain ⟨ptr,cell⟩ := Chain.hasPayload ch h
  exact ⟨(out.same _ _ (.inr (by decide))).trans ptr,
    Merger.Physical.SharedHandle.base_copy cell (fun f hf => out.same _ f (.inr (by omega)))⟩

theorem Change.thread (out : Change X owner H K) (th : Thread H node Y) : Thread K node Y :=
  ⟨th.forward.copy (fun i _ => out.same i 1 (.inr (by decide))),
    th.backward.copy (fun i _ => out.same i 8 (.inr (by decide))),th.unique,out.chain th.cells⟩

theorem Change.meta (out : Change X owner H K) (ch : Merger.Physical.Chain H 1 X) : Meta H K := by
  refine ⟨out.keys.ge,fun _ base => Merger.Physical.SharedHandle.base_copy base
    (fun f hf => out.same _ f (.inr (by omega))),?_⟩
  intro i hi no
  have off : i∉X.map Cell.base := by
    intro hit
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hit
    exact no y rfl (Chain.hasPayload ch hy).2
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  rw [rd]
  exact lookup_of_fields fun f => (out.same _ f (.inl off)).trans
    (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩)

theorem Change.trans (one : Change [x] owner H J) (rest : Change X owner J K)
    (ch : Merger.Physical.Chain H 1 (x::X)) (uniq : x.point∉X.map Cell.point) :
    Change (x::X) owner H K := by
  refine ⟨rest.keys.trans one.keys,?_,?_⟩
  · intro i f h
    simp only [List.map_cons,List.mem_cons] at h
    exact (rest.same i f (by tauto)).trans
      (one.same i f (by simp only [List.map_cons,List.mem_cons,List.map_nil,List.not_mem_nil];tauto))
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · have off : y.base∉X.map Cell.base := by
      intro hit
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
      exact Wire.Mounted.Flat.no_share ch (.tail _ hz) List.mem_cons_self
        (fun h => uniq (List.mem_map.mpr ⟨_,hz,h⟩)) eq
    rw [Pin,rest.same _ _ (.inl off),rest.same _ _ (.inl off)]
    exact one.links y List.mem_cons_self
  exact rest.links y h

end Bind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

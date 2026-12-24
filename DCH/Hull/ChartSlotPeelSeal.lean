module

public import DCH.Hull.ChartSlotPeelTapePack
import Mathlib.Tactic

/-! The protected thread holds a private count, even through nontrivial repairs. -/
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

open JoinLevel (allocated alloc alloc_runs blank rootOf)
open Merger.Physical.SourceSplice (nextAt Links)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem}
namespace Seal

open Lift (moved renamed_read)
variable {g : Names} {h h' : Lift.Host 16}

variable {leaf : ℕ}

structure Book (H : Rows 9) (leaf : ℕ) (Y : List Cell) : Prop where
  thread : Thread H leaf Y
  idle : Dormant H leaf
  count : FingerTree.Code.read H leaf 5=some (.scalar Y.length)
  empty_ : FingerTree.Code.read H leaf 0=some .nil

theorem inactive (copy : Copy H X Y) : ∀i∈Y.map Cell.addr,Dormant H i := by
  induction copy with
  | nil => simp
  | cons row _ _ _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact row.guard_
    exact ih _ h

theorem Book.keep (book : Book H leaf Y) (before : Copy H X Y)
    (after : Copy J X Y) (held : Retained H J) : Book J leaf Y := by
  have same (i) (hi : i∈leaf::Y.map Cell.addr) (f : Fin 9) (ne : f≠6) :
      FingerTree.Code.read J i f=FingerTree.Code.read H i f := by
    have idle : Dormant H i := by
      rcases List.mem_cons.mp hi with rfl|h
      · exact book.idle
      exact inactive before i h
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (read_live idle)
    have rd' : FingerTree.Code.read H i f=some (v f) := by simp [FingerTree.Code.read,rd]
    exact (held idle ne rd').trans rd'.symm
  refine ⟨⟨book.thread.forward.copy (fun i hi => same _ hi 1 (by decide)),
    book.thread.backward.copy ?_,book.thread.unique,after.chain⟩,

    held book.idle (by decide) book.idle,held book.idle (by decide) book.count,
    held book.idle (by decide) book.empty_⟩
  intro i hi
  apply same _ _ 8 (by decide)
  simpa using hi

theorem Book.rename (book : Book H leaf Y) (emb : Embeds g ∅ H J) :
    Book J (g leaf) (Y.map (moved g)) := by
  refine ⟨Lift.renamed_thread emb book.thread,renamed_read emb book.idle,?_,
    renamed_read emb book.empty_⟩
  rw [List.length_map];exact renamed_read emb book.count

theorem copy_read (tape : Copy H X Y)
    (eq : ∀i∈H.keys,∀f,f≠8 → FingerTree.Code.read J i f=FingerTree.Code.read H i f) :
    Copy J X Y := by
  induction tape with
  | nil => exact .nil
  | @cons x y X Y one edge tail_ base _ ih =>
    have live := read_live edge
    refine .cons ⟨one.point,one.base,(eq _ live 2 (by decide)).trans one.guard_,
      (eq _ live 3 (by decide)).trans one.ref⟩
      ((eq _ live 0 (by decide)).trans edge) ((eq _ live 1 (by decide)).trans tail_) ?_ ih
    obtain ⟨v,rd,a,b⟩ := base
    have old := eq y.base (Finmap.mem_of_lookup_eq_some rd)
    have px := old 0 (by decide)
    have py := old 1 (by decide)
    simp [FingerTree.Code.read,rd,a,b] at px py
    obtain ⟨r,hit,first⟩ := px
    exact ⟨r,hit,first,by simpa [hit] using py⟩

end Seal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

module

public import DCH.Hull.ChartSlotSoloTopIndex
import Mathlib.Tactic

/-! The two splices retain the upper directory and its empty right operand. In particular the right header is separate from both counted and private threads. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

variable {M : Rows 9} {L R : List Cell} {zs : List Promotion}
  {S T : Finset Point} {regs : FingerTree.Code.Registers} {es : List Item}
  (pass : Passed H J K M node dir l pre post L R x y xs zs)
  (old : State H regs S dir l r (L++y::R) es)

structure Protected (dir l r : ℕ) (X : List Cell) (es : List Item) (xs : List Cell) : Prop where
  apart : (r::es.map Item.addr).Disjoint (X.map Cell.addr)
  bases : ∀c∈xs,c.base∉[dir,l,r]

theorem header_live (old : State H regs S dir l r X es) (hi : i∈[dir,l,r]) : i∈H.keys := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact read_live old.roots.leftHeader
  · exact read_live old.roots.leftSource.forward.1
  · exact read_live old.roots.rightSource.forward.1

theorem Passed.more (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (live : i∈H.keys) (f : Fin 9) (safe : f≠1 ∧ f≠8 ∧ f≠7 ∧ (f≠2 ∨ i≠node)) :
    FingerTree.Code.read M i f=FingerTree.Code.read H i f := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  have off := pass.made.off live
  obtain ⟨front,back,tmp,choose⟩ := safe
  rw [pass.source.same i f front back tmp (.inl (by
    rw [shells];intro h;exact off (List.mem_append_right _ h))),
    pass.active.same i f front back tmp choose.symm (.inl (by
    rw [slots];intro h;exact off (List.mem_append_left _ h)))]
  simp [FingerTree.Code.read,rd,pass.made.more _ _ rd]

theorem Passed.older (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (live : i∈H.keys) (a : i∉scope node (pre++x::post)) (b : i∉scope l (L++y::R)) (f) :
    FingerTree.Code.read M i f=FingerTree.Code.read H i f := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  have off := pass.made.off live
  rw [pass.source.away i b (by rw [shells];intro h;exact off (List.mem_append_right _ h)),
    pass.active.away i a (by rw [slots];intro h;exact off (List.mem_append_left _ h))]
  simp [FingerTree.Code.read,rd,pass.made.more _ _ rd]

theorem Passed.directory (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (old : State H regs S dir l r (L++y::R) es) :
    Merger.Physical.SharedHandle.Directory M dir (headers l r) := by
  constructor
  · intro d
    exact (pass.more (read_live old.roots.leftHeader) _ (by cases d <;> exact ⟨by decide,by decide,by decide,.inl (by decide)⟩)).trans
      (old.directory.header d)
  intro d
  have ptr := old.directory.parent d
  have off : headers l r d≠node := by
    intro eq
    change FingerTree.Code.read H (headers l r d) 2=some _ at ptr
    rw [eq,pass.original.1.count] at ptr;cases ptr
  exact (pass.more (read_live ptr) _ ⟨by decide,by decide,by decide,.inr off⟩).trans ptr

theorem Passed.unused (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (old : State H regs S dir l r (L++y::R) es)
    (off : r∉(pre++x::post).map Cell.addr) : Thread M r [] := by
  have ne : r≠node := by
    intro eq
    have h : FingerTree.Code.read H r 2=some (.ptr dir) := old.directory.parent true
    rw [eq,pass.original.1.count] at h;cases h
  have diff : r≠l := by
    intro eq
    have head := Wire.thread_head pass.original.2.1
    have right : Wire.word H r 1=some .nil := old.roots.rightSource.forward.1
    rw [eq,head] at right
    cases L <;> cases right
  have safe : r∉scope l (L++y::R) := by
    intro hit
    rcases List.mem_cons.mp hit with eq|mem
    · exact diff eq
    exact old.reserved (.tail _ (.tail _ List.mem_cons_self)) (List.mem_append_left _
      (by simpa only [addresses,List.append_nil] using mem))
  have same := pass.older (read_live old.roots.rightSource.forward.1)
    (fun h => (List.mem_cons.mp h).elim ne off) safe
  exact ⟨⟨(same 1).trans old.roots.rightSource.forward.1,trivial⟩,
    ⟨(same 8).trans old.roots.rightSource.backward.1,trivial⟩,by simp,trivial⟩

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

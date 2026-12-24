module

public import DCH.Hull.ChartSlotSoloTopNames
import Mathlib.Tactic

/-! Recover the ordinary upper merger state. Its logical directory is indexed by the new order, and every old visible point that survives reads the identical locator. -/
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
theorem Passed.index (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (old : State H regs S dir l r (L++y::R) es)
    (safe : Protected dir l r (pre++x::post) es xs)
    (order : (L++aside zs++R).map Cell.point=UpperChain T) :
    Index M regs T dir l r (L++aside zs++R) := by
  have exists_ (c : Cell) (hc : c∈L++aside zs++R) :
      c∈L++y::R ∨ ∃z∈zs,c=z.source := by
    by_cases mem : c∈aside zs
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨z,hz,rfl⟩
    apply Or.inl
    simp only [List.mem_append,List.mem_cons] at hc ⊢;tauto
  refine ⟨old.roots.current,pass.directory old,pass.source.thread,
    pass.unused old (fun h => safe.apart List.mem_cons_self h),?_,order,?_⟩
  · intro i hi hit
    rw [addresses,List.append_nil] at hit
    rcases List.mem_append.mp hit with addr|base
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp addr
      rcases exists_ c hc with prior|⟨z,hz,rfl⟩
      · exact old.reserved hi (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ prior)))
      exact (pass.made.fresh _ hz).2.1 (header_live old hi)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp base
    rcases exists_ c hc with prior|⟨z,hz,rfl⟩
    · exact old.reserved hi (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ prior)))
    exact safe.bases z.child (pass.ordered ▸ List.mem_map_of_mem hz) hi
  intro c hc
  rcases exists_ c hc with prior|⟨z,hz,rfl⟩
  · exact ⟨_,pass.existing old safe prior⟩
  exact ⟨_,pass.created old hz⟩

theorem addr_eq (old : State H regs S dir l r X es) (hx : x∈X) (a : Label H dir l r x i) :
    locate es x.point=i :=
  Word.ptr.inj (Option.some.inj ((label old hx).owner.symm.trans a.owner))

theorem Passed.stable (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (old : State H regs S dir l r (L++y::R) es)
    (safe : Protected dir l r (pre++x::post) es xs)
    {gs} (after : State M regs T dir l r (L++aside zs++R) gs)
    (absent : y.point∉UpperChain T) :
    ∀p∈(side S).visible,p∈(side T).visible → locate gs p=locate es p := by
  intro p hp current
  rw [visible] at hp current
  change p∈(side S).left at hp
  rw [←old.left] at hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  apply addr_eq after _ (pass.existing old safe hc)
  simp only [List.mem_append,List.mem_cons] at hc ⊢
  exact hc.elim (fun h => .inl (.inl h))
    (fun h => .inr (h.resolve_left (fun eq => absent (eq ▸ current))))

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

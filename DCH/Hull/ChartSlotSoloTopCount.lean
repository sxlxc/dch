module

public import DCH.Hull.ChartSlotSoloTopNext
import Mathlib.Tactic

/-! The second splice leaves the already counted upper hull intact, including both endpoint pointers and the original coordinate cells. -/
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
open Merger.Physical.SourceSplice (build_chain)

theorem Spliced.coordinate (upd : Spliced K M l L R (aside zs) y)
    (prior : Thread K l (L++y::R)) (chain : Merger.Physical.Chain K 1 (aside zs))
    (base : Merger.Physical.Base K x) :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read M x.base f=FingerTree.Code.read K x.base f := by
  obtain ⟨row,rd,xx,yy⟩ := base
  have different {cells : List Cell} (cells_ : Merger.Physical.Chain K 1 cells)
      (hit : x.base∈cells.map Cell.addr) : False := by
    obtain ⟨z,hz,addr⟩ := List.mem_map.mp hit
    have h := (Merger.Physical.SourceSplice.Chain.hasPayload cells_ hz).1
    rw [addr,FingerTree.Code.read,rd,Option.map_some,xx] at h;cases h
  have ne : x.base≠l := by
    intro eq
    have hd := Wire.thread_head prior
    rw [Wire.word,←eq,FingerTree.Code.read,rd,Option.map_some,yy] at hd
    cases L <;> cases hd
  exact fun f _ => upd.away x.base (fun h => (List.mem_cons.mp h).elim ne (different prior.cells))
    (different chain) f

theorem Passed.thread (pass : Passed H J K M node dir l pre post L R x y xs zs)
    {n : ℕ} (data : Counted K n X)
    (apart : (scope n X).Disjoint (scope l (L++y::R)++(aside zs).map Cell.addr)) :
    Counted M n X := by
  obtain ⟨prior,chain,_⟩ := (pass.made.layout pass.original).right pass.made pass.active
  have same {i} (hi : i∈scope n X) (f) := pass.source.away i
    (fun h => apart hi (List.mem_append_left _ h)) (fun h => apart hi (List.mem_append_right _ h)) f
  have front := data.chain.forward.copy (fun _ hi => same hi _)
  refine ⟨⟨front,data.chain.backward.copy
    (fun _ hi => same (by simpa only [scope,List.mem_cons,List.mem_reverse] using hi) _),
    data.chain.unique,build_chain _ front.2 ?_⟩,(same List.mem_cons_self _).trans data.count⟩
  intro c hc
  have cell := Merger.Physical.SourceSplice.Chain.hasPayload data.chain.cells hc
  exact ⟨(same (.tail _ (List.mem_map_of_mem hc)) _).trans cell.1,
    Merger.Physical.SharedHandle.base_copy cell.2 (pass.source.coordinate prior chain cell.2)⟩

theorem Passed.counted (pass : Passed H J K M node dir l pre post L R x y xs zs) :
    Counted M node (pre++above zs++post) := by
  refine pass.thread ⟨pass.active.thread,pass.active.count⟩ ?_
  intro i hi hit
  have next : i∈scope node (pre++x::post) ∨ i∈zs.map Promotion.slot := by
    simp only [scope,List.map_append,List.map_cons,List.mem_append,List.mem_cons,slots] at hi ⊢
    tauto
  rcases List.mem_append.mp hit with old|new_
  · rcases next with was|now
    · exact pass.original.2.2 was old
    exact pass.made.off (member pass.original.2.1 old) (List.mem_append_left _ now)
  rw [shells] at new_
  rcases next with was|now
  · exact pass.made.off (member pass.original.1.chain was) (List.mem_append_right _ new_)
  exact pass.made.apart.1 now (List.mem_append_left _ new_)

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

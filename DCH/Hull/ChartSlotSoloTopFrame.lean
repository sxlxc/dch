module

public import DCH.Hull.ChartSlotSoloTopStable
import Mathlib.Tactic

/-! Carry an unrelated counted chain and merger table through the actual upper edit, allowing the same coordinate bases on the two levels. -/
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
open Merger.Physical.SharedHandle.Retained (payload_old)
variable {x' : Cell} {a A B : ℕ} {es' : List Item}

theorem Passed.coordinates (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (base : Merger.Physical.Base H x') :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read M x'.base f=FingerTree.Code.read H x'.base f := by
  have ext : Merger.Physical.Base J x' := by
    obtain ⟨v,hit,xx,yy⟩ := base
    exact ⟨_,pass.made.more _ _ hit,xx,yy⟩
  have updated := pass.active.base (pass.made.layout pass.original).data.chain pass.made.upper ext
  obtain ⟨prior,chain,_⟩ := (pass.made.layout pass.original).right pass.made pass.active
  have final_ := pass.source.coordinate prior chain (Merger.Physical.SharedHandle.base_copy ext updated)
  obtain ⟨v,hit,_⟩ := base
  intro f h
  rw [final_ f h,updated f h]
  simp [FingerTree.Code.read,hit,pass.made.more _ _ hit]

def footprint (node l : ℕ) (X Y : List Cell) :=
  scope node X ++ scope l Y

theorem Passed.hist (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (i : ℕ) (off : i∉footprint node l (pre++x::post) (L++y::R))
    (mem : i∈H.keys) (f) :
    FingerTree.Code.read M i f=FingerTree.Code.read H i f :=
  pass.older mem (fun h => off (List.mem_append_left _ h))
    (fun h => off (List.mem_append_right _ h)) f

theorem Passed.carry (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (data : Counted H a X) (apart : (scope a X).Disjoint (footprint node l (pre++x::post) (L++y::R))) :
    Counted M a X := by
  have same {i} (hi : i∈scope a X) (f) := pass.hist i (fun h => apart hi h) (member data.chain hi) f
  have front := data.chain.forward.copy (fun _ hi => same hi _)
  refine ⟨⟨front,data.chain.backward.copy
    (fun _ hi => same (by simpa only [scope,List.mem_cons,List.mem_reverse] using hi) _),
    data.chain.unique,Merger.Physical.SourceSplice.build_chain _ front.2 ?_⟩,
    (same List.mem_cons_self _).trans data.count⟩
  intro c hc
  have cell := Merger.Physical.SourceSplice.Chain.hasPayload data.chain.cells hc
  exact ⟨(same (.tail _ (List.mem_map_of_mem hc)) _).trans cell.1,
    Merger.Physical.SharedHandle.base_copy cell.2 (pass.coordinates cell.2)⟩

theorem Passed.ready (pass : Passed H J K M node dir l pre post L R x y xs zs)
    {I : Merger.Inputs}
    (prior : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ I a A B X Y es')
    (apart : ∀i∈[a,A,B]++addresses X Y++es'.map Item.addr,
      i∈H.keys ∧ i∉footprint node l (pre++x::post) (L++y::R)) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨regs,M⟩ I a A B X Y es' :=
  Wire.ready_read (m:=⟨regs,H⟩) prior (fun i hi f _ _ _ =>
    pass.hist i (apart _ hi).2 (apart _ hi).1 f)
    (fun _ hc => pass.coordinates (payload_old prior hc).2)

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

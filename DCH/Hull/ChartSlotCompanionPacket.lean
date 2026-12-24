module

public import DCH.Hull.ChartSlotCompanionPivot
import Mathlib.Tactic

/-! Preserve freshly copied return shells through release of the old cache. -/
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

def Separate (d : JoinDelete.Physical.Directory) (K J : Rows 9) (ps : List Point) (w : Word) :=
  ∃xs : List Cell,w=head xs ∧ Merger.Physical.Chain J 1 xs ∧ xs.map Cell.point=ps ∧
    (∀c∈xs,c.base=d.base c.point) ∧ ∀i∈xs.map Cell.addr,i∉K.keys

theorem packet_kept (ext : Extends K m.heap) (index : Grove.Prepare.Operand.Index.Indexed q)
    (old : Separate d K m.heap ps w)
    {low : Cell → Option ℕ} (below : ∀c∈q.fork.upper,ExtractorInstall.Lower (q.kept m) c (low c)) :
    ExtractorInstall.HeldPacket d (q.kept m) root leaf q.fork.upper low ps w := by
  obtain ⟨xs,hd,chain,points,bases,fresh⟩ := old
  have keep (i) (hi : i∈xs.map Cell.addr) (f : Fin 9) (lt : f<2) :
      FingerTree.Code.read (q.kept m) i f=FingerTree.Code.read m.heap i f := by
    have off : i∉q.gone := fun e => fresh i hi (q.upper_live (q.gone_subset e))
    rw [q.kept_read ext off]
    simp [show f≠5 by omega,show f≠6 by omega,show f≠7 by omega]
  have links := (Merger.Physical.SourceSplice.chain_fields chain).copy
    (fun i hi => keep i hi 1 (by decide))
  refine ⟨xs,hd,Merger.Physical.SourceSplice.build_chain xs links ?_,points,bases,?_⟩
  · intro c hc
    have payload := Merger.Physical.SourceSplice.Chain.hasPayload chain hc
    exact ⟨(keep _ (List.mem_map_of_mem hc) 0 (by decide)).trans payload.1,
      q.base_kept ext index payload.2⟩
  intro c hc
  have absent := fresh _ (List.mem_map_of_mem hc)
  have outside (i) (live : i∈K.keys) : c.addr≠i := fun e => absent (e.symm ▸ live)
  refine ⟨outside _ (Finmap.mem_of_lookup_eq_some q.parent.data),
    outside _ (Finmap.mem_of_lookup_eq_some q.extractor.header),?_⟩
  intro x hx
  have live := q.parent.level.cells.live _ (List.mem_map_of_mem hx)
  obtain ⟨r,rd,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload q.parent.level.cells hx).2
  refine ⟨outside _ live,outside _ (Finmap.mem_of_lookup_eq_some rd),?_⟩
  have zero := (below x hx).downward
  rw [q.kept_read ext (q.upper_off hx)] at zero
  intro eq
  simp [List.mem_map_of_mem (f:=Cell.addr) hx,eq,Merger.Physical.SourceSplice.ptr] at zero

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted

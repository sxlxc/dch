module

public import DCH.Hull.ChartSlotCompanionRebuild
import Mathlib.Tactic

/-! Packed chart execution including the recursive calls and publication. Surviving coordinate records, the parent and the detached shell keep their original names. -/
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

local notation "raw_" => native s_ heap

theorem marker_ext (heap : Rows 9) : Extends heap (withMarker heap) := by
  intro i r rd
  have ne : i≠Reserve.high heap := fun eq =>
    Reserve.missing le_rfl (h:=heap) (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  rw [withMarker,Finmap.lookup_insert_of_ne _ ne,rd]

theorem live_base (base : Merger.Physical.Base (withMarker heap) c) : c.base∈heap.keys := by
  obtain ⟨r,rd,x,_⟩ := base
  by_cases eq : c.base=Reserve.high heap
  · rw [withMarker,eq,Finmap.lookup_insert] at rd
    cases Option.some.inj rd
    contradiction
  rw [withMarker,Finmap.lookup_insert_of_ne _ eq] at rd
  exact Finmap.mem_of_lookup_eq_some rd

theorem same_packet (before : Separate d K (withMarker heap) ps w)
    (fixed : ∀i∈heap.keys,g i=i) {w'}
    (after : Packet (directory g d) J ps w') : Packet d J ps w' := by
  obtain ⟨xs,_,ch,points,names,_⟩ := before
  obtain ⟨ys,hd,out,seq,bases⟩ := after.contents
  refine ⟨ys,hd,out,seq,?_⟩
  intro c hc
  have mem : c.point∈xs.map Cell.point := by
    rw [points,←seq];exact List.mem_map_of_mem hc
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  have base := live_base (Merger.Physical.SourceSplice.Chain.hasPayload ch hx).2
  rw [names _ hx,eq] at base
  exact (bases _ hc).trans (fixed _ base)

theorem on_chart (start : Start s_ arena frame heap mate)
    (entry : q.Entered rep raw_ pivot send ps a)
    (recurse : q.Recurse rep raw_ pivot send ps Q step live budget)
    (cache : Paper.Cache) (table : Merger.LocatorTable) (f : Form) :
    ∃ n b u k M next, ∃ g : Names, ∃ J,
      (packed (rebuild Q)).Runs s_ u (13244*charge a b+2814) (s_.size+88*charge a b+20) ∧
      Start u k frame M next ∧ Lift.Kept heap arena mate M k next ∧
      (rebuild Q).Runs raw_ n (charge a b) ((raw_).size+budget+extra (S∪T)) ∧
      q.Repaired rep raw_ pivot send ps step a cache table f n b ∧
      Extends J M ∧ Embeds g ∅ n.heap J ∧ (∀i∈heap.keys,g i=i) ∧
      (∀i,u.reg (reg (pin i))=HeapFrame.word g (n.reg i)) ∧
      (send=true → Packet d M ps (u.reg (reg (pin (0 : Fin 16))))) ∧
      u.reg (reg (pin (2 : Fin 16)))=.ptr pivot.addr ∧ Detached d M pivot.point pivot.addr ∧
      u.reg (reg (pin (12 : Fin 16)))=.ptr root := by
  obtain ⟨n,b,run,result⟩ := q.rebuild_runs entry recurse cache table f
  obtain ⟨u,k,M,next,g,J,sim,after,sub,image,held,ports,kept⟩ :=
    packed_runs (rebuild Q) start run
  have pivotEq := held _ (start.ready.2 (pin (2 : Fin 16)) _ entry.pointer)
  have rootEq := held _ (start.ready.2 (pin (12 : Fin 16)) _ entry.arg)
  refine ⟨n,b,u,k,M,next,g,J,sim,after,kept,run,result,sub,image,held,ports,?_,?_,?_,?_⟩
  · intro yes
    rw [ports]
    exact same_packet (entry.report yes) held
      (Lift.Companion.packet image sub (result.packet yes))
  · rw [ports,result.slot,HeapFrame.word,pivotEq]
  · have same : (directory g d).base pivot.point=d.base pivot.point :=
      held _ (live_base entry.detached.payload.2)
    have det := Lift.Companion.detached image sub result.returned
    rw [pivotEq] at det
    have payload := det.payload
    rw [same] at payload
    exact ⟨payload,det.bottom⟩
  · rw [ports,result.parent,HeapFrame.word,rootEq]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted

module

public import DCH.Merger.Machine.ReplaceResidentCreate
public import DCH.Merger.Machine.ReplaceMeter

/-! Create begins by loading both input packets. Reuse the same
TimeM implementation and the same list-cell convention as Replace. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

def entry (I : Inputs) : TimeM ℕ Memory := do
  let P := Creation.program
  let a ← Metered.marshal P P.blank (fun _ => none) I.left
  let b ← Metered.marshal P a.state (fun _ => none) I.right
  TimeM.tick 2
  let s := P.start b.state P.createLabel a.head b.head
  pure ⟨s.reg,s.heap⟩

theorem entry_spec (I : Inputs) :
    let s := Creation.program.startCreate I.left I.right
    (entry I).ret=⟨s.reg,s.heap⟩ ∧ (entry I).time≤15*(I.left.length+I.right.length)+4 := by
  let P := Creation.program
  have a := Metered.marshal_spec P P.blank (fun _ => none) I.left
  have b := Metered.marshal_spec P (P.marshal P.blank I.left).state (fun _ => none) I.right
  dsimp only [P,Program.marshal] at a b
  simp only [entry,Program.startCreate,Program.marshal,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,
    TimeM.time_pure,TimeM.time_tick,a.1,b.1]
  exact ⟨trivial,by omega⟩

structure Input (m : Memory) (I : Inputs) (A B : List Cell) : Prop where
  left : m.regs 0=head A
  right : m.regs 1=head B
  sa : Chain m.heap 1 A
  sb : Chain m.heap 1 B
  nd : (addresses A B).Nodup
  pa : A.map Cell.point=I.left
  pb : B.map Cell.point=I.right
  live : m.heap.keys.card≤2*(I.left.length+I.right.length)

theorem read_input (I : Inputs) : ∃ A B,Input (entry I).ret I A B := by
  rw [(entry_spec I).1]
  let P := Creation.program
  let a := P.marshal P.blank I.left
  obtain ⟨A,ar⟩ := decode_packet (code:=createCode) (entry:=createStart) P.blank (fun _ => none) I.left (by simp)
  obtain ⟨B,br⟩ := decode_packet (code:=createCode) (entry:=createStart) a.state (fun _ => none) I.right (by simp)
  have nd : (addresses A B).Nodup := by
    rw [Alignment.addresses,List.map_append,List.nodup_append]
    exact ⟨ar.distinct,br.distinct,fun _ ha _ hb eq => br.fresh _ hb (eq ▸ ar.chain.live _ ha)⟩
  refine ⟨A,B,ar.head_eq.symm,br.head_eq.symm,br.old.chain ar.chain,br.chain,nd,ar.values,br.values,?_⟩
  have na : a.state.heap.keys.card≤2*I.left.length := by
    have h : a.state.heap.keys.card≤P.blank.heap.keys.card+2*I.left.length := ar.size
    simpa [Program.blank] using h
  exact br.size.trans (by rw [Nat.mul_add]; exact Nat.add_le_add_right na _)

end Source

end Startup

end DCH.Merger.Physical.PaperReplace

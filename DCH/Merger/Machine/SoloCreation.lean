module

public import DCH.Merger.Machine.SoloRepresentation
import Mathlib.Tactic

/-! Public creation, including caller base identities, every return,
and a representation suitable for subsequent replacements. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloMachine
open PointerMachine FingerTree.Code SourceSplice

set_option maxHeartbeats 4000000 in
theorem create (I : Inputs) (legal : I.Legal) (d : Bool) (empty : I.side (!d)=[]) (reuse : Point → Option ℕ) :
    let a := program.marshal program.blank I.left
    let b := program.marshalUsing a.state reuse I.right
    let st := program.start b.state program.createLabel a.head b.head
    (∀ p∈I.right, ∀ i, reuse p=some i → (p,i)∈a.bases) →
    (∃ r, program.evaluates st r) ∧ ∀ r, program.evaluates st r →
      ∃ loc bases, Rep r.state I loc bases ∧
        (∀ p i, (p,i)∈a.bases → bases false p=i) ∧ (∀ p i, (p,i)∈b.bases → bases true p=i) ∧
        r.output=I.visible.map loc.locate ∧ r.time≤14*(I.left.length+I.right.length)+26 ∧
        r.peak≤3*(I.left.length+I.right.length)+1 := by
  dsimp only
  intro permitted
  let a := program.marshal program.blank I.left
  let b := program.marshalUsing a.state reuse I.right
  let st := program.start b.state program.createLabel a.head b.head
  let m : Memory := ⟨st.reg,st.heap⟩
  obtain ⟨A,aa⟩ := decode_packet (code:=text_) (entry:=start) program.blank (fun _ => none) I.left (by simp)
  change Decoded program.blank a I.left A at aa
  obtain ⟨B,bb⟩ := decode_packet (code:=text_) (entry:=start) a.state reuse I.right (by
    intro p hp i eq
    have h := permitted p hp i eq
    rw [←aa.bases] at h
    obtain ⟨q,mem,e⟩ := List.mem_map.mp h
    obtain ⟨ep,eb⟩ := Prod.mk.inj e
    obtain ⟨r,lk,x,y⟩ := (Chain.hasPayload aa.chain mem).2
    exact ⟨r,eb ▸ lk,ep ▸ x,ep ▸ y⟩)
  change Decoded a.state b I.right B at bb
  let xs := if d then B else A
  have points : xs.map Cell.point=I.side d := by cases d <;> first | exact aa.values | exact bb.values
  have cells : Chain m.heap 1 xs := by cases d <;> first | exact bb.old.chain aa.chain | exact bb.chain
  have first : m.regs 0=head A := by
    simpa [m,st,Program.start,show program.port 0=(0 : Fin 10) from rfl,show program.port 1=(1 : Fin 10) from rfl,Function.update] using aa.head_eq.symm
  have second : m.regs 1=head B := by simpa [m,st,Program.start,show program.port 1=(1 : Fin 10) from rfl] using bb.head_eq.symm
  have root : m.regs 9=.nil := by simp [m,st,Program.start,show program.port 0=(0 : Fin 10) from rfl,
    show program.port 1=(1 : Fin 10) from rfl,Function.update,bb.registers,aa.registers,Program.blank]
  have inputs : (if m.regs 0=.nil then m.regs 1 else m.regs 0)=head xs := by
    rw [first,second]
    cases d with
    | false =>
      have eb : B=[] := List.map_eq_nil_iff.mp (bb.values.trans empty)
      cases A <;> simp [xs,head,eb]
    | true =>
      have ea : A=[] := List.map_eq_nil_iff.mp (aa.values.trans empty)
      simp [xs,head,ea]
  obtain ⟨r,root_,run,out,th,hdr,tm,pk,sz⟩ := create_run m xs cells root inputs
  have exists_ : program.evaluates st r := run
  refine ⟨⟨r,exists_⟩,?_⟩
  intro v ev
  obtain rfl := program.evaluation_unique ev exists_
  have lenA : A.length=I.left.length := by simpa using congrArg List.length aa.values
  have lenB : B.length=I.right.length := by simpa using congrArg List.length bb.values
  have len : xs.length=I.left.length+I.right.length := by
    cases d <;> simp [Inputs.side] at empty <;> simp [xs,empty,lenA,lenB]
  have heapA : a.state.heap.keys.card≤2*I.left.length := by simpa [Program.blank] using aa.size
  have heapB : m.heap.keys.card≤a.state.heap.keys.card+2*I.right.length := bb.size
  have rep := canonical_rep legal empty points th hdr (by omega)
  let loc := locations v.state xs
  have nd := (BaseChain.of_canonical (legal.side_canonical d)).increasing.imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have uq : (xs.map Cell.point).Nodup := points ▸ nd
  have owned (ys : List Cell) (sub : ys⊆xs) (p : Point) (i : ℕ) (mem : (p,i)∈ys.map (fun z => (z.point,z.base))) :
      searchBase xs p=i := by
    obtain ⟨q,h,e⟩ := List.mem_map.mp mem
    obtain ⟨ep,eb⟩ := Prod.mk.inj e
    exact ep ▸ eb ▸ searchBase_mem uq (sub h)
  have subA : A⊆xs := by
    cases d with
    | false => exact List.Subset.refl _
    | true => have ea := List.map_eq_nil_iff.mp (aa.values.trans empty); simp [ea]
  have subB : B⊆xs := by
    cases d with
    | true => exact List.Subset.refl _
    | false => have eb := List.map_eq_nil_iff.mp (bb.values.trans empty); simp [eb]
  refine ⟨loc,baseTable xs,rep,fun p i h => owned A subA p i (aa.bases ▸ h),fun p i h => owned B subB p i (bb.bases ▸ h),?_,by omega,by omega⟩
  rw [out,Solo.visible d legal empty,←points,List.map_map]
  exact List.map_congr_left (fun q h => (SourceRows.address_eq uq h).symm)

end DCH.Merger.Physical.SoloMachine

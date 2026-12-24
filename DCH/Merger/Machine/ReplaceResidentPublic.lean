module

public import DCH.Merger.Machine.ReplaceResidentCreate

/-! Public creation with optional base reuse. All costs, the visible
locators and the private incidence rooms belong to one evaluated program.
The source table records the addresses chosen by the actual marshaller. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode
open scoped Classical

abbrev residentABI := interface residentCreate
def residentConstant := 134+117+initCost 0+rowStep.cost+markStep.cost+4

theorem resident_public (I : Inputs) (legal : I.Legal) (reuse : Point→Option ℕ) :
    let first := residentABI.marshal residentABI.blank I.left
    let next := residentABI.marshalUsing first.state reuse I.right
    let entry := residentABI.start next.state residentABI.createLabel first.head next.head
    (∀ p∈I.right,∀ i,reuse p=some i → (p,i)∈first.bases) →
    (∃ res,residentABI.evaluates entry res) ∧ ∀ res,residentABI.evaluates entry res →
      ∃ (A B : List Cell) (loc : LocatorTable) (room : Point→Bool→ℕ),
        EntryImage res.state.heap I loc.locate (fun d => cells d A B) ∧ Rooms.EmptyIndex res.state.heap loc.locate A B room ∧
        Rooms.PrivateTable res.state.heap I loc.locate A B room ∧
        (∀ p i,(p,i)∈first.bases → basesOf A B false p=i) ∧ (∀ p i,(p,i)∈next.bases → basesOf A B true p=i) ∧
        loc.Valid I ∧ (∀ q∈I.visible,residentABI.operations.read res.state (loc.locate q)=some q) ∧
        res.output=I.visible.map loc.locate ∧ res.time≤residentConstant*(1+I.left.length+I.right.length) ∧
        res.peak≤6*(I.left.length+I.right.length)+3 ∧ res.state.heap.keys.card≤5*(I.left.length+I.right.length)+3 := by
  dsimp only
  intro allowed
  let P := Creation.program
  let a := P.marshal P.blank I.left
  let b := P.marshalUsing a.state reuse I.right
  let wa := residentABI.marshal residentABI.blank I.left
  let wb := residentABI.marshalUsing wa.state reuse I.right
  let s : Mem := ⟨(residentABI.start wb.state residentABI.createLabel wa.head wb.head).reg,wb.state.heap⟩
  let m : Memory := ⟨(s.base (R:=10) (K:=182)).reg,s.heap⟩
  have am := marshal_wide residentCreate P.blank residentABI.blank rfl (fun _ => none) I.left
  have bm := marshal_wide residentCreate a.state wa.state am.1 reuse I.right
  obtain ⟨A,aa⟩ := decode_packet (code:=createCode) (entry:=createStart) P.blank (fun _ => none) I.left (by simp)
  change Decoded P.blank a I.left A at aa
  obtain ⟨B,bb⟩ := decode_packet (code:=createCode) (entry:=createStart) a.state reuse I.right (by
    intro p hp i eq
    have h : (p,i)∈a.bases := am.2.2 ▸ allowed p hp i eq
    rw [←aa.bases] at h
    obtain ⟨c,hc,id⟩ := List.mem_map.mp h
    obtain ⟨ep,eb⟩ := Prod.mk.inj id
    obtain ⟨row,lk,x,y⟩ := (StaticCreate.row_of_mem aa.chain hc).2
    exact ⟨row,eb ▸ lk,ep ▸ x,ep ▸ y⟩)
  change Decoded a.state b I.right B at bb
  have heap : b.state.heap=m.heap := bm.1
  have lp : m.regs 0=head A := (show m.regs 0=wa.head from rfl).trans (aa.head_eq.trans am.2.1).symm
  have rp : m.regs 1=head B := (show m.regs 1=wb.head from rfl).trans (bb.head_eq.trans bm.2.1).symm
  have nd : (addresses A B).Nodup := by
    rw [addresses,List.map_append,List.nodup_append]
    exact ⟨aa.distinct,bb.distinct,fun _ ha _ hb eq => bb.fresh _ hb (eq ▸ aa.chain.live _ ha)⟩
  obtain ⟨res,loc,room,ev,img,rooms,table_,out,work,peak,space⟩ := resident_create m (s.extra (R:=10) (K:=182)) I legal A B lp rp
    (heap ▸ bb.old.chain aa.chain) (heap ▸ bb.chain) nd aa.values bb.values
  have init : ((⟨m.regs,m.heap⟩ : Store 10 9).extend (s.extra (R:=10) (K:=182)))=s := Store.extend_base (R:=10) (K:=182) s
  rw [init] at ev
  exact ⟨⟨res,ev⟩,fun other run => by
    obtain rfl := Program.evaluation_unique ev run
    let tab : LocatorTable := ⟨loc,residentABI.read res.state⟩
    have nl : A.length=I.left.length := by simpa using congrArg List.length aa.values
    have nr : B.length=I.right.length := by simpa using congrArg List.length bb.values
    have asz : a.state.heap.keys.card≤2*I.left.length := by
      have f := aa.size;simpa [Program.blank] using f
    have bsz : b.state.heap.keys.card≤a.state.heap.keys.card+2*I.right.length := bb.size
    have bound : m.heap.keys.card≤2*(I.left.length+I.right.length) := by rw [←heap];omega
    have count := Rooms.selected_length A B
    have len := Nat.mul_le_mul_right (rowStep.cost+2+(markStep.cost+2)) (Creation.visible_length I)
    refine ⟨A,B,tab,room,img,rooms,table_,?_,?_,img.read_wide residentCreate,img.read_wide residentCreate,out,?_,by omega,by omega⟩
    · intro p i mem
      have m0 : (p,i)∈a.bases := am.2.2 ▸ mem
      rw [←aa.bases] at m0
      obtain ⟨q,hq,id⟩ := List.mem_map.mp m0;obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
      exact SoloMachine.searchBase_mem (aa.values ▸ legal.1 ▸ (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))) hq
    · intro p i mem
      rw [←bm.2.2,←bb.bases] at mem
      obtain ⟨q,hq,id⟩ := List.mem_map.mp mem;obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
      exact SoloMachine.searchBase_mem (bb.values ▸ legal.2 ▸ (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))) hq
    · rw [init_affine,nl,nr] at work
      unfold residentConstant
      rw [show 1+I.left.length+I.right.length=1+(I.left.length+I.right.length) by omega,Nat.mul_add,Nat.mul_one]
      nlinarith only [work,len,Nat.zero_le ((I.left.length+I.right.length)*(117+initCost 0))]⟩

end DCH.Merger.Physical.PaperReplace

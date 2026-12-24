module

public import DCH.Merger.Machine.CreateGapCall

/-! Public native Create with input packets, public output, and reusable
bridge records for sources separated in either horizontal orientation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode
open scoped Classical

abbrev gapABI := interface create

set_option maxRecDepth 12000 in
theorem create_public (I : Inputs) (legal : I.Legal) (gp : GeneralPosition I.points) {g : Bool}
    (split : Separated (I.side g).toFinset (I.side (!g)).toFinset) (reuse : Point→Option ℕ) :
    let first := gapABI.marshal gapABI.blank I.left
    let next := gapABI.marshalUsing first.state reuse I.right
    let entry := gapABI.start next.state gapABI.createLabel first.head next.head
    (∀ p∈I.right,∀ i,reuse p=some i → (p,i)∈first.bases) →
    (∃ res,gapABI.evaluates entry res) ∧ ∀ res,gapABI.evaluates entry res →
      ∃ (A B : List Cell) (loc : LocatorTable) (room : Point→Bool→ℕ),
        Image res.state.heap I A B loc.locate room ∧
        (∀ p i,(p,i)∈first.bases → basesOf A B false p=i) ∧ (∀ p i,(p,i)∈next.bases → basesOf A B true p=i) ∧
        loc.Valid I ∧ (∀ q∈I.visible,gapABI.operations.read res.state (loc.locate q)=some q) ∧
        res.output=I.visible.map loc.locate ∧ res.time≤coefficient*(1+I.left.length+I.right.length) ∧
        res.peak≤6*(I.left.length+I.right.length)+3 ∧ res.state.heap.keys.card≤5*(I.left.length+I.right.length)+3 := by
  dsimp only
  intro allowed
  let P := Creation.program
  let a := P.marshal P.blank I.left
  let b := P.marshalUsing a.state reuse I.right
  let wa := gapABI.marshal gapABI.blank I.left
  let wb := gapABI.marshalUsing wa.state reuse I.right
  let s : Mem := ⟨(gapABI.start wb.state gapABI.createLabel wa.head wb.head).reg,wb.state.heap⟩
  let m : Memory := ⟨(s.base (R:=10) (K:=182)).reg,s.heap⟩
  have am := marshal_wide create P.blank gapABI.blank rfl (fun _ => none) I.left
  have bm := marshal_wide create a.state wa.state am.1 reuse I.right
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
  obtain ⟨res,loc,room,ev,img,out,time,peak,space⟩ := create_call m (s.extra (R:=10) (K:=182)) I legal gp split A B lp rp
    (heap ▸ bb.old.chain aa.chain) (heap ▸ bb.chain) nd aa.values bb.values
  have init : ((⟨m.regs,m.heap⟩ : Store 10 9).extend (s.extra (R:=10) (K:=182)))=s := Store.extend_base (R:=10) (K:=182) s
  rw [init] at ev
  exact ⟨⟨res,ev⟩,fun other run => by
    obtain rfl := Program.evaluation_unique ev run
    let tab : LocatorTable := ⟨loc,gapABI.read res.state⟩
    have nl : A.length=I.left.length := by simpa using congrArg List.length aa.values
    have nr : B.length=I.right.length := by simpa using congrArg List.length bb.values
    have asz : a.state.heap.keys.card≤2*I.left.length := by
      have f := aa.size;simpa [Program.blank] using f
    have bsz : b.state.heap.keys.card≤a.state.heap.keys.card+2*I.right.length := bb.size
    have bound : m.heap.keys.card≤2*(I.left.length+I.right.length) := by rw [←heap];omega
    have count := Rooms.selected_length A B
    refine ⟨A,B,tab,room,img,?_,?_,img.public_.read_wide create,img.public_.read_wide create,out,?_,by omega,by omega⟩
    · intro p i mem
      have m0 : (p,i)∈a.bases := am.2.2 ▸ mem
      rw [←aa.bases] at m0
      obtain ⟨q,hq,id⟩ := List.mem_map.mp m0;obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
      exact SoloMachine.searchBase_mem (aa.values ▸ legal.1 ▸ (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))) hq
    · intro p i mem
      rw [←bm.2.2,←bb.bases] at mem
      obtain ⟨q,hq,id⟩ := List.mem_map.mp mem;obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
      exact SoloMachine.searchBase_mem (bb.values ▸ legal.2 ▸ (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))) hq
    · rw [nl,nr] at time
      exact time.trans (by simpa [Nat.add_assoc] using work_linear _ _ (Creation.visible_length I))⟩

end DCH.Merger.Physical.PaperReplace.GapCreate

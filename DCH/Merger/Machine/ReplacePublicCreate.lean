module

public import DCH.Merger.Machine.ReplaceCreate

/-! Creation and subsequent locator dereference using the public merger
calling convention. Both packets are marshalled by the public interface. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation
open SharedHandle.Alignment BridgeCode
open scoped Classical

abbrev abi := interface create

/-- Register-bank extension does not change the addresses, links or payload
of a marshalled packet. No conversion of its heap is executed. -/
theorem marshal_wide (P : Routine R F) (s : Creation.program.machine.State) (t : (interface P).machine.State) (heap : s.heap=t.heap)
    (reuse : Point→Option ℕ) (L : List Point) :
    let a := Creation.program.marshalUsing s reuse L
    let b := (interface P).marshalUsing t reuse L
    a.state.heap=b.state.heap ∧ a.head=b.head ∧ a.bases=b.bases := by
  induction L with
  | nil => exact ⟨heap,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨same,head_,bases⟩ := ih
    cases v : reuse p <;> simp only [Program.marshalUsing,v,Program.allocPair,PointerMachine.State.fresh,
      same,head_,bases] <;> constructor <;> first | rfl | (constructor <;> first | rfl | trivial)

theorem marshal_same (s : Creation.program.machine.State) (t : abi.machine.State) (heap : s.heap=t.heap)
    (reuse : Point→Option ℕ) (L : List Point) :
    let a := Creation.program.marshalUsing s reuse L
    let b := abi.marshalUsing t reuse L
    a.state.heap=b.state.heap ∧ a.head=b.head ∧ a.bases=b.bases := by
  exact marshal_wide create s t heap reuse L

theorem EntryImage.read_wide (P : Routine R F) {t : (interface P).machine.State} {I src loc} (img : EntryImage t.heap I loc src)
    (p : Point) (visible : p∈I.visible) : (interface P).read t (loc p)=some p := by
  obtain ⟨dir,l,r,es,regs,state,agree⟩ := img.table
  obtain ⟨d,hp⟩ := Retained.visible_owned I visible
  obtain ⟨q,hq,rfl⟩ := state.find hp
  have source : q∈src false++src true := by cases d <;> first | exact List.mem_append_left _ hq | exact List.mem_append_right _ hq
  rw [←agree _ (List.mem_map_of_mem (f:=Cell.point) source)]
  obtain ⟨e,he,oc,pt,id⟩ := state.members hq
  obtain ⟨base,hand⟩ := (state.refs e he).1
  obtain ⟨side,c,member,b⟩ := hand.owned
  obtain ⟨qpt,_,row,lk,x,y⟩ := hand.rows side c member
  obtain ⟨handle,fetch_,word_⟩ := fetch hand.primary
  have hx : c.point=q.point := qpt.trans pt.symm
  change t.heap.lookup e.addr=some handle at fetch_
  change t.heap.lookup c.base=some row at lk
  change (interface P).read t (locate es q.point)=some q.point
  rw [id,Program.read]
  have base_ : (interface P).baseOf t e.addr=some base := by
    unfold Program.baseOf
    rw [fetch_]
    change (match handle 0 with | .ptr i => some i | _ => none)=some base
    rw [word_]
  rw [base_,Option.bind_some,←b]
  unfold Program.pointAt
  rw [lk]
  change (match row 0 with | .scalar a => (match row 1 with | .scalar b => some (a,b) | _ => none) | _ => none)=some q.point
  rw [x,y];exact congrArg some hx

theorem EntryImage.read {t : abi.machine.State} {I src loc} (img : EntryImage t.heap I loc src)
    (p : Point) (visible : p∈I.visible) : abi.read t (loc p)=some p := img.read_wide create p visible

/-- Exact linear coefficient and additive constant for the initialization
sweep, derived from its two compiled loops. -/
theorem init_affine (n : ℕ) : initCost n = initCost 0+n*(rowStep.cost+2+(markStep.cost+2)) := by
  simp only [initCost,sewCost,stitchCost,markCost,Nat.zero_mul,Nat.mul_add];omega

def createConstant := 112+95+initCost 0+rowStep.cost+markStep.cost+4

theorem create_public (I : Inputs) (legal : I.Legal) :
    (∃ res,abi.operations.create I.left I.right res) ∧ ∀ res,abi.operations.create I.left I.right res →
      ∃ (src : Bool→List Cell) (loc : LocatorTable),
        EntryImage res.state.heap I loc.locate src ∧ loc.Valid I ∧
        (∀ q∈I.visible, abi.operations.read res.state (loc.locate q)=some q) ∧
        res.output=I.visible.map loc.locate ∧ res.time≤createConstant*(1+I.left.length+I.right.length) ∧
        res.peak≤4*(I.left.length+I.right.length)+3 ∧
        res.state.heap.keys.card≤3*(I.left.length+I.right.length)+3 := by
  let P := Creation.program
  let a := P.marshal P.blank I.left
  let b := P.marshal a.state I.right
  let t := abi.startCreate I.left I.right
  let s : Mem := ⟨t.reg,t.heap⟩
  let m : Memory := ⟨(s.base (R:=10) (K:=182)).reg,s.heap⟩
  have leftMatch := marshal_same P.blank abi.blank rfl (fun _ => none) I.left
  have rightMatch := marshal_same a.state (abi.marshal abi.blank I.left).state leftMatch.1 (fun _ => none) I.right
  obtain ⟨A,ar⟩ := decode_packet (code:=createCode) (entry:=createStart) P.blank (fun _ => none) I.left (by simp)
  obtain ⟨B,br⟩ := decode_packet (code:=createCode) (entry:=createStart) a.state (fun _ => none) I.right (by simp)
  have heap : b.state.heap=m.heap := rightMatch.1
  have leftPos : m.regs 0=head A := (show m.regs 0=(abi.marshal abi.blank I.left).head from rfl).trans
    (ar.head_eq.trans leftMatch.2.1).symm
  have rightPos : m.regs 1=head B := (show m.regs 1=(abi.marshal (abi.marshal abi.blank I.left).state I.right).head from rfl).trans
    (br.head_eq.trans rightMatch.2.1).symm
  have nd : (addresses A B).Nodup := by
    rw [addresses,List.map_append,List.nodup_append]
    exact ⟨ar.distinct,br.distinct,fun _ ha _ hb eq => br.fresh _ hb (eq ▸ ar.chain.live _ ha)⟩
  obtain ⟨res,loc,ev,img,out,time,peak,live⟩ := create_runs m (s.extra (R:=10) (K:=182)) I legal A B leftPos rightPos
    (heap ▸ br.old.chain ar.chain) (heap ▸ br.chain) nd ar.values br.values
  have init : ((⟨m.regs,m.heap⟩ : Store 10 9).extend (s.extra (R:=10) (K:=182)))=s := Store.extend_base (R:=10) (K:=182) s
  rw [init] at ev
  have run : abi.operations.create I.left I.right res := ev
  refine ⟨⟨res,run⟩,fun other result => ?_⟩
  obtain rfl := Program.evaluation_unique run result
  let tab : LocatorTable := ⟨loc,abi.read res.state⟩
  have nl : A.length=I.left.length := by simpa using congrArg List.length ar.values
  have nr : B.length=I.right.length := by simpa using congrArg List.length br.values
  have asz : a.state.heap.keys.card≤2*I.left.length := by
    have h : a.state.heap.keys.card ≤ P.blank.heap.keys.card+2*I.left.length := ar.size
    simpa [Program.blank] using h
  have bsz : b.state.heap.keys.card≤a.state.heap.keys.card+2*I.right.length := br.size
  have hs : m.heap.keys.card≤2*(I.left.length+I.right.length) := by rw [←heap];omega
  have bound := Creation.visible_length I
  have times := Nat.mul_le_mul_right (rowStep.cost+2+(markStep.cost+2)) bound
  refine ⟨_,tab,img,img.read,img.read,out,?_,by omega,by omega⟩
  rw [init_affine,nl,nr] at time
  unfold createConstant
  rw [show 1+I.left.length+I.right.length=1+(I.left.length+I.right.length) by omega,Nat.mul_add,Nat.mul_one]
  nlinarith only [time,times,Nat.zero_le ((I.left.length+I.right.length)*(95+initCost 0))]

end DCH.Merger.Physical.PaperReplace

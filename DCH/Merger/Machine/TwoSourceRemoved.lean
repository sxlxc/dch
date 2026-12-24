module

public import DCH.Merger.Machine.RemoveCall
public import DCH.Merger.Machine.PacketOwnership
public import DCH.Merger.Machine.TwoSourceRetained
import Mathlib.Tactic

/-! Removal from either source through the combined program's public
calling convention. This includes emptiness, shared coordinates and
bases, stable visible handles, and ordered public answers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open HullRefresh (len)
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def dropAt (d : Bool) (i : Fin (len (removeCode d))) := Link.right (Fintype.card (Pos RetainedTest.blocks)) (Link.left (Retained.program d).length i)
theorem code_drop (d) (i) : editCode d (dropAt d i)=Link.rename (dropAt d) (removeCode d i) := by
  simp only [editCode,choices,dropAt,Branch.switch_right,Branch.either_left,SoloReplace.rename_comp];rfl

theorem dropped {s m : Memory} {I dir l r A B es d p L xs pkt} (data : Native.Input s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    ∃ n : Memory,Trace (withCode (editCode d)) ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (dropAt d) (⟨removeStart d,n.regs,n.heap⟩ : (removeRoutine d).machine.State)) 11 m.heap.keys.card ∧
      Native.Input s n xs pkt I dir l r A B es d p L := by
  obtain ⟨z,hz,pt⟩ := data.ready.find legal.present
  have hp := pt ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=d) hz)
  obtain ⟨⟨base,v⟩,_⟩ := data.ready.indexed.refs p hp
  obtain ⟨t,y,member,eq⟩ := v.owned
  obtain ⟨point,_,row,lk,bx,by'⟩ := v.rows t y member
  let h : Cell := ⟨locate es p,base,p⟩
  have pay : HasPayload m.heap h := by
    change FingerTree.Code.read m.heap (locate es p) 0=some (.ptr base) ∧ ∃ row, m.heap.lookup base=some row ∧ row 0=.scalar p.1 ∧ row 1=.scalar p.2
    exact ⟨Extends.read data.ext v.primary,⟨row,eq ▸ data.ext _ row lk,point ▸ bx,point ▸ by'⟩⟩
  obtain ⟨n,test,heap,regs⟩ := RetainedTest.correct (q:=h) data.ready.legal (data.source ▸ legal) pay data.chain data.arg data.head
  have outcome : RetainedTest.answer (decide (h.point∈xs.map Cell.point))=3 := by simp [RetainedTest.answer,h,data.source,gone]
  rw [outcome] at test
  have path := Branch.head (choices d) (select d) test (Flow.halt RetainedTest.blocks (b:=3) rfl rfl n)
  have walk : Trace (withCode (editCode d)) ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (dropAt d) (⟨removeStart d,n.regs,n.heap⟩ : (removeRoutine d).machine.State)) 11 m.heap.keys.card := by
    simpa only [editStart,editCode,select,SoloReplace.entries,ite_false,dropAt,Link.liftState,Flow.state,RetainedTest.At,heap,max_self] using path
  obtain ⟨a,b,c⟩ := SoloReplace.markPort regs
  exact ⟨n,walk,⟨data.ready,data.cover,data.source,data.bases,heap ▸ data.chain,heap ▸ data.ext,data.fresh,
    heap ▸ data.size,heap ▸ data.packet,a.trans data.arg,b.trans data.head,c.trans data.root⟩⟩

set_option maxHeartbeats 2000000 in
theorem removed (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (gone : p∉L) (reuse : Point → Option ℕ) :
    let pack := program.marshalUsing s reuse L
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
    let I' := I.replace d p L
    (∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) →
    (∃ res,program.evaluates first res) ∧ ∀ res,program.evaluates first res →
      ∃ loc' bs',Native.Rep res.state I' loc' bs' ∧ bs.update bs' I d p pack.bases ∧
        (∀ q∈I.visible,q∈I'.visible → loc'.locate q=loc.locate q) ∧
        (∀ q∈I.visible,∀ i,program.baseOf s (loc.locate q)=some i → bs'.owns I' q i →
          program.baseOf res.state (loc'.locate q)=some i) ∧
        res.output=(I.report I').map loc'.locate ∧ res.time≤136*(1+I.left.length+I.right.length+L.length) ∧
        res.peak≤5*(1+I.left.length+I.right.length+L.length) ∧ (L=[] → p∈I.side (!d) → res.time≤78) := by
  dsimp only;intro policy
  obtain ⟨dir,l,r,A,B,es,xs,data,rfl,assign⟩ := Native.input (ca:=start) (la:=left) (ra:=right) rep d p L reuse policy
  have priv := Native.input_bases_private data policy
  let pack := program.marshalUsing s reuse L
  let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
  let m := Native.memory first
  obtain ⟨n,guard_,newInput⟩ := dropped data legal gone
  obtain ⟨v,call,loc',bs',valid,bases,stable,keep,out,time,space,shared⟩ := remove_call newInput legal gone priv
  obtain ⟨u,uev,uo,ur,uh,ut,up⟩ := Branch.continueCall (ca:=removeStart d) (la:=removeStart d) (ra:=removeStart d)
    (cb:=editStart d) (lb:=editStart d) (rb:=editStart d) (dropAt d) (code_drop d) guard_ call
  obtain ⟨res,ev,ro,rr,rh,rt,rp⟩ := Branch.transport (cb:=start) (lb:=left) (rb:=right) (editAt d) (code_edit d) uev
  have init : Link.liftState code (editAt d) (⟨editStart d,m.regs,m.heap⟩ : (withCode (editCode d)).State)=first := by
    change (⟨editAt d (editStart d),first.reg,first.heap⟩ : program.machine.State)=_
    rw [adapt];rfl
  change program.evaluates (Link.liftState code (editAt d) (⟨editStart d,m.regs,m.heap⟩ : (withCode (editCode d)).State)) res at ev
  rw [init] at ev
  refine ⟨⟨res,ev⟩,fun z exec => ?_⟩
  obtain rfl := Program.evaluation_unique ev exec
  refine ⟨loc',bs',Native.change_state (rr.trans ur).symm (rh.trans uh).symm valid,bases,
    fun q hq hq' => (stable q hq hq').trans (congrFun assign q).symm,?_,ro.trans (uo.trans out),by omega,?_,fun e h => by have := shared e h;omega⟩
  · intro q vis i before after
    apply Native.base_iff.mpr
    rw [rh,uh]
    exact keep q vis i (assign ▸ Native.base_iff.mp before) after
  · have old := data.ready.size data.cover
    change s.heap.keys.card≤3*(1+I.left.length+I.right.length) at old
    have sz := data.size
    change m.heap.keys.card≤s.heap.keys.card+2*L.length at sz
    change u.peak≤max m.heap.keys.card v.peak at up
    omega

end DCH.Merger.Physical.TwoSource

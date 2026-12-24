module

public import DCH.Merger.Machine.SharedExit
public import DCH.Merger.Machine.RemovalCover
import Mathlib.Tactic

/-! The general two-source removal entry restores the public state and
returns exactly the newly visible coordinates. This complete scan has
a linear worst-case work bound in the input size and the packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

abbrev removeRoutine (d : Bool) := standard (removeCode d) (removeStart d)

theorem remove_call {s m : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.Input s m xs pkt I dir l r A B es d p L) (legal : LegalReplace I d p L)
    (gone : p∉L) (privacy : ∀ z∈xs,z.base∉[dir,l,r]) :
    let I' := I.replace d p L
    ∃ res : CallResult (removeRoutine d).machine.State, (removeRoutine d).evaluates ⟨removeStart d,m.regs,m.heap⟩ res ∧
      ∃ loc bs,Native.Rep res.state I' loc bs ∧ (basesOf A B).update bs I d p pkt ∧
      (∀ q∈I.visible,q∈I'.visible → loc.locate q=locate es q) ∧
      (∀ q∈I.visible,∀ i,FingerTree.Code.read s.heap (locate es q) 0=some (.ptr i) → bs.owns I' q i →
        FingerTree.Code.read res.state.heap (loc.locate q) 0=some (.ptr i)) ∧
      res.output=(I.report I').map loc.locate ∧
      res.time≤125*(1+I.left.length+I.right.length+L.length) ∧
      res.peak≤5*(1+I.left.length+I.right.length+L.length) ∧ (L=[] → p∈I.side (!d) → res.time≤67) := by
  obtain rfl := data.source.symm
  obtain ⟨n,u,v,ids,old,pre,post,first,done_⟩ := prepare_run data legal gone
  obtain ⟨part,pt,reg,splice_,heap,root,null,op⟩ := done_
  subst p
  let ctx : RemovalModel.Context d s m u I dir l r A B es pre old post xs ids pkt := ⟨data.openInput,part,legal,gone,reg.output⟩
  let st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt := ⟨ctx,splice_,heap,root,null⟩
  have staged := st.staged privacy
  obtain ⟨z,call,reported,indexed,keys,basefield,tm,pk,short⟩ := st.publish privacy op
  obtain ⟨fs,table,agree⟩ := indexed.table
  have cover := st.covered data.cover data.packet keys table agree
  let loc : LocatorTable := ⟨locate fs,SharedExit.program.read z.state⟩
  let bs := basesOf ctx.A' ctx.B'
  have post : Native.Rep z.state ctx.next loc bs := ⟨dir,l,r,_,_,fs,table,cover,rfl,rfl⟩
  have path := Branch.head SharedExit.code (fun _ => SharedExit.start) first (prepareRemove d).halt
  obtain ⟨res,ev,out,regs,hk,clock,peak⟩ := Branch.continueCall (ca:=SharedExit.start) (la:=SharedExit.start) (ra:=SharedExit.start)
    (cb:=removeStart d) (lb:=removeStart d) (rb:=removeStart d) (Link.right (prepareRemove d).length)
    (fun i => Branch.switch_right _ _ _ i) path call
  have assignment (p : Point) (mem : p∈ctx.next.visible) : loc.locate p=ctx.loc p := agree p (staged.mem_visible mem)
  have output : res.output=(I.report ctx.next).map loc.locate := by
    rw [out,reported]
    apply List.map_congr_left
    intro p h;exact (assignment p (List.mem_filter.mp h).1).symm
  have work (side_ : Bool) : (cells side_ A B).length≤A.length+B.length := by cases side_ <;> simp [cells]
  have total : ctx.A'.length+ctx.B'.length+1=A.length+B.length+xs.length := by
    have len := congrArg List.length part
    cases d <;> simp [RemovalModel.Context.A',RemovalModel.Context.B',RemovalModel.Context.chain,RemovalModel.chain,cells] at len ⊢ <;> omega
  have lenA : A.length=I.left.length := by simpa using congrArg List.length data.ready.left
  have lenB : B.length=I.right.length := by simpa using congrArg List.length data.ready.right
  have lnA : ctx.A'.length=ctx.next.left.length := by simpa only [List.length_map] using congrArg List.length (show ctx.A'.map Cell.point=ctx.next.left from ctx.nextSide false)
  have lnB : ctx.B'.length=ctx.next.right.length := by simpa only [List.length_map] using congrArg List.length (show ctx.B'.map Cell.point=ctx.next.right from ctx.nextSide true)
  have lenH := visible_length ctx.next
  have reportSize : z.output.length≤ctx.next.visible.length := reported ▸ (by rw [List.length_map];exact List.length_filter_le ..)
  have init := data.ready.size data.cover
  have inHeap := data.size
  have cap := first.last_size
  have born : newCount (oldAt I es (cells (!d) A B)) xs≤xs.length :=
    RemovalModel.newly_count _ _ ▸ List.length_filter_le ..
  have oppositeSize := work (!d)
  have finalTime : res.time≤125*(1+I.left.length+I.right.length+(xs.map Cell.point).length) := by
    change z.time≤60*(ctx.A'.length+ctx.B'.length)+18*ctx.next.visible.length+41 at tm
    change res.time≤45*xs.length+6*(if xs=[] then 0 else (cells (!d) A B).length)+65+1+z.time at clock
    split at clock <;> simp only [List.length_map] <;> omega
  have finalSpace : res.peak≤5*(1+I.left.length+I.right.length+(xs.map Cell.point).length) := by
    change res.peak≤max (max (m.heap.keys.card+newCount _ xs) n.heap.keys.card) z.peak at peak
    simp only [List.length_map] at inHeap ⊢
    omega
  have quick (empty : xs.map Cell.point=[]) (shared : old.point∈I.side (!d)) : res.time≤67 := by
    have nil_ := List.map_eq_nil_iff.mp empty
    obtain ⟨y,hy,pt⟩ := data.ready.find shared
    have h : Retained.opposite d A B old=some y := by
      unfold Retained.opposite;rw [←pt];exact partner_eq (data.ready.order _) hy
    have pay := short (by simp [h])
    change res.time≤45*xs.length+6*(if xs=[] then 0 else (cells (!d) A B).length)+65+1+z.time at clock
    simp only [nil_,List.length_nil,ite_true,Nat.mul_zero,Nat.zero_add] at clock;omega
  refine ⟨res,ev,loc,bs,Native.change_state regs.symm hk.symm post,ctx.bases,
    fun q hq hq' => (assignment q hq').trans (ctx.stable hq),?_,output,finalTime,finalSpace,quick⟩
  intro q vis i prev own
  obtain ⟨side_,mem,_⟩ := (show ∃ t, q∈ctx.next.side t ∧ bs t q=i from own)
  have mem' := mem
  rw [←ctx.nextSide] at mem'
  obtain ⟨z',hz,eq⟩ := List.mem_map.mp mem'
  have inSource := Retained.side_in (ctx.cellSide side_ ▸ hz)
  have locate_ := agree q (eq ▸ List.mem_map_of_mem (f:=Cell.point) inSource)
  change FingerTree.Code.read res.state.heap (locate fs q) 0=some (.ptr i)
  rw [hk,locate_,basefield];exact st.preserve vis prev own

end DCH.Merger.Physical.TwoSource

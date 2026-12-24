module

public import DCH.Merger.ReportCredit
public import DCH.Merger.Machine.CreatedState
import Mathlib.Tactic

/-! End-to-end public creation for arbitrary convex input chains, including
coincident coordinates and caller-selected shared bases. The result uses
stable union handles and the official output-list ownership convention. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

abbrev createCode := Branch.switchCode prepare.code finishCode (fun _ => finishStart)
abbrev createStart := Link.left (HullRefresh.len finishCode) prepare.first
abbrev program := standard createCode createStart

def Rep (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bases : Bases) :=
  ∃ dir lh rh A B es, Ready ⟨s.reg,s.heap⟩ I dir lh rh A B es ∧ Covered s.heap dir lh rh A B es ∧ loc=⟨locate es,program.read s⟩ ∧ bases=basesOf A B

theorem run_framed_clean (m : Memory) (I : Inputs) (legal : I.Legal) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨createStart,m.regs,m.heap⟩ r ∧
      ∃ dir lh rh es, Ready ⟨r.state.reg,r.state.heap⟩ I dir lh rh A B es ∧ r.output=I.visible.map (locate es) ∧
        r.time≤112*(A.length+B.length)+94 ∧ r.peak≤m.heap.keys.card+2*(A.length+B.length)+3 ∧
        r.state.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
        r.state.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∪ (es.map Item.addr).toFinset ∧
        (∀ i∈[dir,lh,rh]++es.map Item.addr,i∉m.heap.keys) ∧
        (∀ i row,m.heap.lookup i=some row → i∉addresses A B → r.state.heap.lookup i=some row) ∧
        ∀q∈I.points,q∉I.visible → FingerTree.Code.read r.state.heap (locate es q) 5=some .nil := by
  have incA : Alignment.Increasing A := by
    have h : (A.map Cell.point).Pairwise (fun p q => p.1<q.1) := pa ▸ legal.1 ▸ upperChain_increasing _
    simpa only [Alignment.Increasing,List.pairwise_map] using h
  have incB : Alignment.Increasing B := by
    have h : (B.map Cell.point).Pairwise (fun p q => p.1<q.1) := pb ▸ legal.2 ▸ upperChain_increasing _
    simpa only [Alignment.Increasing,List.pairwise_map] using h
  obtain ⟨dir,lh,rh,n,es,init,prep,sz,keys,fresh,unchanged⟩ := prepare_framed m A B lhs rhs a b nd incA incB
  obtain ⟨r,ev,out,root,post,tm,peak⟩ := finish_run n prep I legal pa pb nd
  have prefix_ := Branch.head finishCode (fun _ => finishStart) init prepare.halt
  obtain ⟨v,done_,report,regs,heap,steps,space⟩ := Branch.continueCall (cb:=createStart) (lb:=createStart) (rb:=createStart)
    (Link.right prepare.length) (fun i => Branch.switch_right _ _ _ i) prefix_ ev
  have hreg : v.state.reg 9=.ptr dir := by rw [regs]; exact root
  have ready := prep.published I legal pa pb nd (⟨v.state.reg,v.state.heap⟩ : Memory) hreg (heap ▸ post)
  have count := visible_length I
  have a_len : A.length=I.left.length := by simpa using congrArg List.length pa
  have b_len : B.length=I.right.length := by simpa using congrArg List.length pb
  have outlen : r.output.length=I.visible.length := by simp [out]
  have finalSize : v.state.heap.keys.card=n.heap.keys.card := by rw [heap,post.size]
  change v.peak≤max (max (m.heap.keys.card+A.length+B.length+3) n.heap.keys.card) r.peak at space
  refine ⟨v,done_,dir,lh,rh,es,ready,report.trans out,by omega,by omega,by omega,by rw [heap,post.size,keys],fresh,by
    intro i row lk away
    obtain ⟨saved,noHandle⟩ := unchanged _ _ lk away
    have miss : i∉I.visible.map (locate es) := by
      intro hit
      obtain ⟨p,hp,addr⟩ := List.mem_map.mp hit
      obtain ⟨u,aligned,_⟩ := prep.initial
      have src := upperVertices_subset _ (mem_upperChain.mp hp)
      change p∈I.left.toFinset∪I.right.toFinset at src
      have found : ∃ q∈A++B,q.point=p := by
        rw [←pa,←pb] at src
        rcases Finset.mem_union.mp src with left|right
        · obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp left)
          exact ⟨q,List.mem_append_left _ hq,eq⟩
        · obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp right)
          exact ⟨q,List.mem_append_right _ hq,eq⟩
      obtain ⟨q,hq,rfl⟩ := found
      obtain ⟨e,he,_,_,_,name⟩ := aligned.member hq
      exact noHandle (addr ▸ name ▸ List.mem_map_of_mem he)
    rw [heap]
    exact lookup_of_fields fun f => (post.outside i away miss f).trans (by simp [FingerTree.Code.read,saved]),?_⟩
  intro q hq hidden
  have owned : q∈(A++B).map Cell.point := by simpa [Inputs.points,←pa,←pb] using hq
  obtain ⟨u,aligned,_⟩ := prep.initial
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp owned
  obtain ⟨e,he,_,_,pt,eq⟩ := aligned.member hc
  have away : e.addr∉addresses A B := fun h => ready.separate (List.mem_map_of_mem he) h
  have unseen : e.addr∉I.visible.map (locate es) := by
    intro h;obtain ⟨p,vis,loc⟩ := List.mem_map.mp h
    have vmem := upperVertices_subset _ (mem_upperChain.mp vis)
    have pm : p∈(A++B).map Cell.point := by simpa [Inputs.points,←pa,←pb] using vmem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp pm
    obtain ⟨v,hv,_,_,at_,id⟩ := aligned.member hb
    have same := List.inj_on_of_nodup_map aligned.handles hv he (id.symm.trans loc)
    exact hidden ((at_.trans (same ▸ pt.symm)) ▸ vis)
  rw [eq,heap];exact (post.outside e.addr away unseen 5).trans (aligned.clearIncoming e he)


theorem run_framed (m : Memory) (I : Inputs) (legal : I.Legal) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨createStart,m.regs,m.heap⟩ r ∧
      ∃ dir lh rh es, Ready ⟨r.state.reg,r.state.heap⟩ I dir lh rh A B es ∧ r.output=I.visible.map (locate es) ∧
        r.time≤112*(A.length+B.length)+94 ∧ r.peak≤m.heap.keys.card+2*(A.length+B.length)+3 ∧
        r.state.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
        r.state.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∪ (es.map Item.addr).toFinset ∧
        (∀ i∈[dir,lh,rh]++es.map Item.addr,i∉m.heap.keys) ∧
        ∀ i row,m.heap.lookup i=some row → i∉addresses A B → r.state.heap.lookup i=some row := by
  obtain ⟨r,ev,dir,l,k,es,ready,out,time,peak,space,keys,fresh,frame,_⟩ := run_framed_clean m I legal A B lhs rhs a b nd pa pb
  exact ⟨r,ev,dir,l,k,es,ready,out,time,peak,space,keys,fresh,frame⟩

theorem run (m : Memory) (I : Inputs) (legal : I.Legal) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨createStart,m.regs,m.heap⟩ r ∧
      ∃ dir lh rh es, Ready ⟨r.state.reg,r.state.heap⟩ I dir lh rh A B es ∧ r.output=I.visible.map (locate es) ∧
        r.time≤112*(A.length+B.length)+94 ∧ r.peak≤m.heap.keys.card+2*(A.length+B.length)+3 ∧
        r.state.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
        r.state.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∪ (es.map Item.addr).toFinset := by
  obtain ⟨r,ev,dir,lh,rh,es,ready,out,time,peak,space,keys,_⟩ := run_framed m I legal A B lhs rhs a b nd pa pb
  exact ⟨r,ev,dir,lh,rh,es,ready,out,time,peak,space,keys⟩

theorem create (I : Inputs) (legal : I.Legal) (reuse : Point → Option ℕ) :
    let a := program.marshal program.blank I.left
    let b := program.marshalUsing a.state reuse I.right
    let st := program.start b.state program.createLabel a.head b.head
    (∀ p∈I.right, ∀ addr, reuse p=some addr → (p,addr)∈a.bases) →
    (∃ r, program.evaluates st r) ∧ ∀ r, program.evaluates st r →
      ∃ loc bases, Rep r.state I loc bases ∧
        (∀ p i, (p,i)∈a.bases → bases false p=i) ∧ (∀ p i, (p,i)∈b.bases → bases true p=i) ∧
        r.output=I.visible.map loc.locate ∧ r.time≤112*(I.left.length+I.right.length)+94 ∧
        r.peak≤4*(I.left.length+I.right.length)+3 ∧ r.state.heap.keys.card≤3*(I.left.length+I.right.length)+3 := by
  dsimp only
  intro allowed
  let a := program.marshal program.blank I.left
  let b := program.marshalUsing a.state reuse I.right
  let st := program.start b.state program.createLabel a.head b.head
  obtain ⟨A,aa⟩ := decode_packet (code:=createCode) (entry:=createStart) program.blank (fun _ => none) I.left (by simp)
  change Decoded program.blank a I.left A at aa
  obtain ⟨B,bb⟩ := decode_packet (code:=createCode) (entry:=createStart) a.state reuse I.right (by
    intro p hp addr eq
    have yes := allowed p hp addr eq
    rw [←aa.bases] at yes
    obtain ⟨c,mem,id⟩ := List.mem_map.mp yes
    obtain ⟨ep,eb⟩ := Prod.mk.inj id
    obtain ⟨r,lk,x,y⟩ := (StaticCreate.row_of_mem aa.chain mem).2
    exact ⟨r,eb ▸ lk,ep ▸ x,ep ▸ y⟩)
  change Decoded a.state b I.right B at bb
  let m : Memory := ⟨st.reg,st.heap⟩
  have l : m.regs 0=head A := by simp [m,st,Program.start,show program.port 0=(0 : Fin 10) from rfl,show program.port 1=(1 : Fin 10) from rfl,Function.update,aa.head_eq]
  have t : m.regs 1=head B := by simp [m,st,Program.start,show program.port 1=(1 : Fin 10) from rfl,bb.head_eq]
  have nd : (addresses A B).Nodup := by
    rw [addresses,List.map_append,List.nodup_append]
    exact ⟨aa.distinct,bb.distinct,fun _ ha _ hb eq => bb.fresh _ hb (eq ▸ aa.chain.live _ ha)⟩
  obtain ⟨r,ev,dir,lh,rh,es,ready,out,tm,pk,size,keys⟩ := run m I legal A B l t (bb.old.chain aa.chain) bb.chain nd aa.values bb.values
  refine ⟨⟨r,ev⟩,fun v vrun => ?_⟩
  obtain rfl := Program.evaluation_unique ev vrun
  let loc : LocatorTable := ⟨locate es,program.read r.state⟩
  have covered : Covered r.state.heap dir lh rh A B es := by
    intro i hi
    rw [keys] at hi
    simp only [List.mem_toFinset,footprint,List.mem_cons,List.mem_append,List.map_append]
    rcases Finset.mem_union.mp hi with hs|he
    · simp only [Finset.mem_insert] at hs
      rcases hs with h|h|h|h
      · tauto
      · tauto
      · tauto
      · have initial : i∈b.state.heap.keys := h
        rcases bb.cover i initial with prior|shell|base
        · rcases aa.cover i prior with impossible|leftShell|leftBase
          · simp [Program.blank] at impossible
          · tauto
          · tauto
        · tauto
        · tauto
    · exact Or.inr (Or.inr (Or.inr (by simp [List.mem_toFinset.mp he])))
  refine ⟨loc,basesOf A B,⟨dir,lh,rh,A,B,es,ready,covered,rfl,rfl⟩,?_,?_,out,?_,?_,?_⟩
  · intro p i mem
    rw [←aa.bases] at mem
    obtain ⟨q,hq,id⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
    exact SoloMachine.searchBase_mem (aa.values ▸ legal.1 ▸ (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))) hq
  · intro p i mem
    rw [←bb.bases] at mem
    obtain ⟨q,hq,id⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
    exact SoloMachine.searchBase_mem (bb.values ▸ legal.2 ▸ (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))) hq
  all_goals
    have al : A.length=I.left.length := by simpa using congrArg List.length aa.values
    have bl : B.length=I.right.length := by simpa using congrArg List.length bb.values
    have sa := aa.size
    have sb := bb.size
    change a.state.heap.keys.card≤0+2*I.left.length at sa
    change m.heap.keys.card≤a.state.heap.keys.card+2*I.right.length at sb
    omega

end DCH.Merger.Physical.SharedHandle.Creation

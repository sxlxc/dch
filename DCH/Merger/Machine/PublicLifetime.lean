module

public import DCH.Merger.Machine.RemovalLifetime
public import DCH.Merger.Machine.TwoSourcePublic
import Mathlib.Tactic

/-! The public entry preserves caller-owned fields on addresses surviving
a replacement. A register-only comparison dispatches to either renewal
or removal; the phase-by-phase proofs rule out address recycling. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open HullRefresh (len)
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

private theorem guardPass : PhaseCode.Pass true (instruction RetainedTest.blocks) := by
  apply PhaseCode.flow;intro i;fin_cases i <;> rfl

private theorem dropped_path {s m : Memory} {I dir l r A B es d p L xs pkt} (data : Native.Input s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    ∃ n : Memory,Trace (withCode (editCode d)) ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (dropAt d) (⟨removeStart d,n.regs,n.heap⟩ : (removeRoutine d).machine.State)) 11 m.heap.keys.card ∧
      (∀ i ∈ m.heap.keys, Lifetime.Path (withCode (editCode d)) i ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (dropAt d) (⟨removeStart d,n.regs,n.heap⟩ : (removeRoutine d).machine.State))) ∧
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
  refine ⟨n,walk,?_,⟨data.ready,data.cover,data.source,data.bases,heap ▸ data.chain,heap ▸ data.ext,data.fresh,
    heap ▸ data.size,heap ▸ data.packet,a.trans data.arg,b.trans data.head,c.trans data.root⟩⟩
  intro i hi
  have safe := (Lifetime.growth guardPass test hi).head (choices d) (select d) (Flow.halt RetainedTest.blocks (b:=3) rfl rfl n)
  simpa only [editStart,editCode,select,SoloReplace.entries,ite_false,dropAt,Link.liftState,Flow.state,RetainedTest.At] using safe

private theorem keep_path (d : Bool) (m : Memory) (h : ℕ) (x : Cell) (base : ℕ)
    (record : FingerTree.Code.read m.heap h 0=some (.ptr base)) (data : Base m.heap ⟨h,base,x.point⟩)
    (cx : Chain m.heap 1 [x]) (p : m.regs 0=.ptr h) (q : m.regs 1=.ptr x.addr) :
    ∃ n : Memory, Trace (withCode (editCode d)) ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (keepAt d) (⟨(Retained.program d).first,n.regs,n.heap⟩ : (Retained.routine d).machine.State))
      11 m.heap.keys.card ∧
      (∀ i ∈ m.heap.keys, Lifetime.Path (withCode (editCode d)) i ⟨editStart d,m.regs,m.heap⟩
      (Link.liftState (editCode d) (keepAt d) (⟨(Retained.program d).first,n.regs,n.heap⟩ : (Retained.routine d).machine.State))) ∧ n.heap=m.heap ∧ n.regs 0=m.regs 0 ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 := by
  obtain ⟨n,test,heap,regs⟩ := RetainedTest.run m ⟨h,base,x.point⟩ [x] ⟨record,data⟩ cx p q
  have walk : Trace (machine RetainedTest.blocks) (RetainedTest.At 0 m) (RetainedTest.At 4 n) 10 m.heap.keys.card := by
    simpa [RetainedTest.answer] using test
  have path := Branch.head (choices d) (select d) walk (halt RetainedTest.blocks (b:=4) rfl rfl n)
  refine ⟨n,by simpa only [editStart,editCode,select,ite_true,keepAt,Link.liftState,Flow.state,RetainedTest.At,heap,max_self] using path,
    ?_,heap,SoloReplace.markPort regs⟩
  intro i hi
  have safe := (Lifetime.growth guardPass walk hi).head (choices d) (select d) (halt RetainedTest.blocks (b:=4) rfl rfl n)
  simpa only [editStart,editCode,select,ite_true,keepAt,Link.liftState,Flow.state,RetainedTest.At] using safe

private theorem removed_lifetime (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (gone : p∉L) (reuse : Point → Option ℕ) :
    let pack := program.marshalUsing s reuse L
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
    (∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) →
    ∀ res,program.evaluates first res → ∀ i∈first.heap.keys,i∈res.state.heap.keys →
      Lifetime.Keeps program.machine first i := by
  dsimp only;intro policy
  obtain ⟨dir,l,r,A,B,es,xs,data,rfl,assign⟩ := Native.input (ca:=start) (la:=left) (ra:=right) rep d p L reuse policy
  have priv := Native.input_bases_private data policy
  let pack := program.marshalUsing s reuse L
  let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
  let m := Native.memory first
  obtain ⟨n,guard_,guardLive,newInput⟩ := dropped_path data legal gone
  obtain ⟨v,call,loc',bs',valid,bases,stable,keep,out,time,space,shared⟩ := remove_call newInput legal gone priv
  obtain ⟨u,uev,uo,ur,uh,ut,up⟩ := Branch.continueCall (ca:=removeStart d) (la:=removeStart d) (ra:=removeStart d)
    (cb:=editStart d) (lb:=editStart d) (rb:=editStart d) (dropAt d) (code_drop d) guard_ call
  obtain ⟨res,ev,ro,rr,rh,rt,rp⟩ := Branch.transport (cb:=start) (lb:=left) (rb:=right) (editAt d) (code_edit d) uev
  have init : Link.liftState code (editAt d) (⟨editStart d,m.regs,m.heap⟩ : (withCode (editCode d)).State)=first := by
    change (⟨editAt d (editStart d),first.reg,first.heap⟩ : program.machine.State)=_
    rw [adapt];rfl
  change program.evaluates (Link.liftState code (editAt d) (⟨editStart d,m.regs,m.heap⟩ : (withCode (editCode d)).State)) res at ev
  rw [init] at ev
  intro z exec i initial after
  obtain rfl := Program.evaluation_unique ev exec
  have old := guardLive i initial
  have live := remove_lifetime newInput legal gone priv call old.last ((rh.trans uh) ▸ after)
  change Lifetime.Keeps program.machine first i
  rw [←init]
  exact Lifetime.mapped _ (code_edit d) (Lifetime.before old (Lifetime.mapped _ (code_drop d) live))

private theorem retained_lifetime (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (keep : p∈L) (reuse : Point → Option ℕ) :
    let pack := program.marshalUsing s reuse L
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
    (∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) →
    ∀ res,program.evaluates first res → ∀ i∈first.heap.keys,i∈res.state.heap.keys →
      Lifetime.Keeps program.machine first i := by
  dsimp only;intro policy
  obtain ⟨dir,l,r,A,B,es,xs,data,rfl,where_⟩ := Native.input (ca:=start) (la:=left) (ra:=right) rep d p L reuse policy
  obtain rfl := Solo.retain_one data.ready.legal legal keep
  obtain ⟨old,hm,pt⟩ := data.ready.find legal.present
  subst p
  cases xs with
  | nil => have impossible := data.source;contradiction
  | cons x xs =>
    obtain ⟨xp,rest⟩ := List.cons.inj data.source
    obtain rfl : xs=[] := List.map_eq_nil_iff.mp rest
    let pack := program.marshalUsing s reuse [old.point]
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate old.point)) pack.head
    let m := Native.memory first
    have before := data.ready
    have mem := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=d) hm)
    obtain ⟨⟨base,va⟩,_⟩ := before.indexed.refs _ mem
    obtain ⟨t,z,occ,bid⟩ := va.owned
    obtain ⟨eq,_,row⟩ := va.rows t z occ
    have br : Base m.heap ⟨locate es old.point,base,x.point⟩ := by
      obtain ⟨baseRow,lk,bx,by'⟩ := row
      exact ⟨baseRow,bid ▸ data.ext _ baseRow lk,(eq.trans xp.symm) ▸ bx,(eq.trans xp.symm) ▸ by'⟩
    have phys : Chain m.heap 1 [x] := data.chain
    obtain ⟨n,guard_,guardLive,heap,h0,h1,h9⟩ := keep_path d m _ x base (Extends.read data.ext va.primary) br phys data.arg data.head
    let ctx : Retained.Context (Native.memory s) n I dir l r A B es d old x :=
      ⟨before,hm,heap ▸ data.ext,data.fresh _ (by simp),heap ▸ Chain.hasPayload phys List.mem_cons_self,xp,
        h0.trans data.arg,h1.trans data.head⟩
    have spare := Native.input_base data (fun i eq => policy old.point List.mem_cons_self i eq)
    obtain ⟨v,call,newLoc,newBs,valid,bases,locs,uses,out,tm,pk⟩ := Retained.returning ctx data.cover
      (h9.trans data.root) spare (fun i hi => by simpa using data.packet i (heap ▸ hi))
    obtain ⟨u,editEval,uo,ur,uh,ut,up⟩ := Branch.continueCall (ca:=(Retained.program d).first) (la:=(Retained.program d).first) (ra:=(Retained.program d).first)
      (cb:=editStart d) (lb:=editStart d) (rb:=editStart d) (keepAt d) (code_keep d) guard_ call
    obtain ⟨res,ev,ro,rr,rh,rt,rp⟩ := Branch.transport (cb:=start) (lb:=left) (rb:=right) (editAt d) (code_edit d) editEval
    have init : Link.liftState code (editAt d) (⟨editStart d,m.regs,m.heap⟩ : (withCode (editCode d)).State)=first := by
      change (⟨editAt d (editStart d),first.reg,first.heap⟩ : program.machine.State)=_
      rw [adapt];rfl
    rw [init] at ev
    intro z exec i initial after
    obtain rfl := Program.evaluation_unique ev exec
    have old := guardLive i initial
    have live := Lifetime.dropCall (a:=(Retained.program d).code) (ca:=(Retained.program d).first)
      (la:=(Retained.program d).first) (ra:=(Retained.program d).first) call (PhaseCode.retained d) ((rh.trans uh) ▸ after)
    change Lifetime.Keeps program.machine first i
    rw [←init]
    exact Lifetime.mapped _ (code_edit d) (Lifetime.before old (Lifetime.mapped _ (code_keep d) live))

theorem replace_fields (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (reuse : Point → Option ℕ) (policy : ∀ q∈L,∀ i,reuse q=some i → bs.owns I q i)
    (e : RecordFields.Extra K) :
    let pack := program.marshalUsing s reuse L
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
    ∀ res,program.evaluates first res →
      ∃ next,(Wide.program program K).evaluates (RecordFields.state e first) (Wide.result program next res) ∧
        ∀ i∈first.heap.keys,i∈res.state.heap.keys → next i=e i := by
  dsimp only
  intro res ev
  apply Lifetime.fields ev
  by_cases h : p∈L
  · exact retained_lifetime s I loc bs rep d p L legal h reuse policy res ev
  · exact removed_lifetime s I loc bs rep d p L legal h reuse policy res ev

theorem create_fields (I : Inputs) (legal : I.Legal) (reuse : Point → Option ℕ)
    (e : RecordFields.Extra K) :
    let a := program.marshal program.blank I.left
    let b := program.marshalUsing a.state reuse I.right
    let st := program.start b.state program.createLabel a.head b.head
    (∀ q∈I.right,∀ i,reuse q=some i → (q,i)∈a.bases) →
    ∀ res,program.evaluates st res →
      ∃ next,(Wide.program program K).evaluates (RecordFields.state e st) (Wide.result program next res) ∧
        ∀i∈st.heap.keys,next i=e i := by
  dsimp only; intro allowed
  let small := Creation.program
  let aa := small.marshal small.blank I.left
  let bb := small.marshalUsing aa.state reuse I.right
  let a := program.marshal program.blank I.left
  let b := program.marshalUsing a.state reuse I.right
  have leftMem := Native.same_marshal (a:=createCode) (ca:=createStart) (la:=createStart) (ra:=createStart)
    (b:=code) (cb:=start) (lb:=left) (rb:=right) (s:=small.blank) (t:=program.blank) rfl (fun _ => none) I.left
  obtain ⟨old,newHead,basesL⟩ := leftMem
  change Native.memory aa.state=Native.memory a.state at old
  change aa.head=a.head at newHead
  change aa.bases=a.bases at basesL
  obtain ⟨both,tailHead,basesR⟩ := Native.same_marshal (ca:=createStart) (la:=createStart) (ra:=createStart)
    (cb:=start) (lb:=left) (rb:=right) old reuse I.right
  change Native.memory bb.state=Native.memory b.state at both
  change bb.head=b.head at tailHead
  change bb.bases=b.bases at basesR
  obtain ⟨⟨v,go⟩,_⟩ := Creation.create I legal reuse (fun p hp i eq => basesL ▸ allowed p hp i eq)
  have initial : Link.liftState code createAt (small.start bb.state small.createLabel aa.head bb.head)=
      program.start b.state program.createLabel a.head b.head := by
    obtain ⟨reg,heap⟩ := Memory.mk.inj both
    change (⟨start,Function.update (Function.update (show Fin 10 → Word from bb.state.reg) 0 aa.head) 1 bb.head,bb.state.heap⟩ : (withCode code).State)=
      ⟨start,Function.update (Function.update (show Fin 10 → Word from b.state.reg) 0 a.head) 1 b.head,b.state.heap⟩
    rw [reg,heap,newHead,tailHead]
  intro res ev
  obtain ⟨next,eval_,t,run,_,protect⟩ := Wide.evaluates _ ev e
  refine ⟨next,eval_,?_⟩
  intro i hi
  have old : i∈(small.start bb.state small.createLabel aa.head bb.head).heap.keys := by
    rw [←initial] at hi
    exact hi
  have travel := Lifetime.growCall (a:=createCode) (ca:=createStart) (la:=createStart) (ra:=createStart) go PhaseCode.creation old
  obtain ⟨last,halt,path⟩ := Lifetime.mapped _ code_create travel
  rw [initial] at path
  exact protect _ (Lifetime.live path halt run.exec run.halted)

end DCH.Merger.Physical.TwoSource

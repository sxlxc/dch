module

public import DCH.Merger.Machine.TwoSourceCreate
import Mathlib.Tactic

/-! A retained replacement is a complete operation on the same public
machine used for creation and for both update directions. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem retained (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (keep : p∈L) (reuse : Point → Option ℕ) :
    let pack := program.marshalUsing s reuse L
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
    let I' := I.replace d p L
    (∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) →
    (∃ res,program.evaluates first res) ∧ ∀ res,program.evaluates first res →
      ∃ loc' bs',Native.Rep res.state I' loc' bs' ∧ bs.update bs' I d p pack.bases ∧
        (∀ q∈I.visible,q∈I'.visible → loc'.locate q=loc.locate q) ∧
        (∀ q∈I.visible,∀ i,program.baseOf s (loc.locate q)=some i → bs'.owns I' q i →
          program.baseOf res.state (loc'.locate q)=some i) ∧
        res.output=(I.report I').map loc'.locate ∧ res.time≤48 ∧ res.peak≤3*(1+I.left.length+I.right.length)+2 := by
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
    have heapBound := before.size data.cover
    have size : m.heap.keys.card≤3*(1+I.left.length+I.right.length)+2 := by
      have cap := data.size
      change m.heap.keys.card≤s.heap.keys.card+2*1 at cap
      exact cap.trans (Nat.add_le_add_right heapBound 2)
    have mem := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=d) hm)
    obtain ⟨⟨base,va⟩,_⟩ := before.indexed.refs _ mem
    obtain ⟨t,z,occ,bid⟩ := va.owned
    obtain ⟨eq,_,row⟩ := va.rows t z occ
    have br : Base m.heap ⟨locate es old.point,base,x.point⟩ := by
      obtain ⟨baseRow,lk,bx,by'⟩ := row
      exact ⟨baseRow,bid ▸ data.ext _ baseRow lk,(eq.trans xp.symm) ▸ bx,(eq.trans xp.symm) ▸ by'⟩
    have phys : Chain m.heap 1 [x] := data.chain
    obtain ⟨n,guard_,heap,h0,h1,h9⟩ := keep_prefix d m _ x base (Extends.read data.ext va.primary) br phys data.arg data.head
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
    refine ⟨⟨res,ev⟩,fun z eval_ => ?_⟩
    obtain rfl := Program.evaluation_unique ev eval_
    rw [Retained.unchanged]
    have memEq : res.state.heap=v.state.heap := rh.trans uh
    have same := Native.change_state (rr.trans ur).symm memEq.symm valid
    refine ⟨newLoc,newBs,same,?_,fun q hq _ => (locs _ hq).trans (congrFun where_ q).symm,?_,?_,by omega,?_⟩
    · have id : [(x.point,x.base)]=pack.bases := data.bases
      exact id ▸ bases
    · intro q hq i prev next
      apply Native.base_iff.mpr
      rw [memEq]
      exact uses q hq i (by rw [←where_];exact Native.base_iff.mp prev) next
    · rw [ro,uo,out,Retained.no_report];rfl
    · change v.peak≤n.heap.keys.card at pk
      rw [heap] at pk;omega

end DCH.Merger.Physical.TwoSource

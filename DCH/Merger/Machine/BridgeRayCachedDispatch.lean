module

public import DCH.Merger.Machine.BridgeRayActive

/-! From a repaired persistent ray finger, recognize the active directed
event and run FindBridge, updating the public partner link. All work
outside the recorded bridge walk is bounded by an absolute constant. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def cachedDispatch (g left : Bool) : Routine R F :=
  .seq 5 ((acceptedProbe left).code 5) (.branch (.equal 18 5) (.skip R F) (launch g left))

theorem cached_dispatch (s : Mem) (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (ex : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ i,Thread s.heap (roots i) (xs i))
    (pts : ∀ i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (headers : ∀ i,s.reg (header i)=.ptr (roots i))
    (cur : positioned s (atTip (oriented left (xs g)) left (tipOf (xs (!g)) left))) (tip_ : s.reg 36=word (tipOf (xs (!g)) left))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (lo hi : Option Cell) (gl : s.reg 1=word lo) (gh : s.reg 3=word hi)
    (lv : ∀ c∈lo,HasPayload s.heap c) (hv : ∀ c∈hi,HasPayload s.heap c)
    (bank : Bool→List Saved) (saved : ∀ i,SavedRows s i (xs i) (bank i))
    (loc : Point→ℕ) (lookup : ∀ i,∀ c∈xs i,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ i,∀ c∈xs i,loc c.point∈s.heap.keys) :
    ∃ (t : Mem) (e : Option ExecutedSearch),
      (cachedDispatch g left).Runs s t ((acceptedProbe left).cost+2+extra g left e) s.size ∧
      e.isSome=(requested g left J lo hi).isSome ∧ (e=none → t.heap=s.heap) ∧
      ∀ w∈e,∃ z,requested g left J lo hi=some z ∧ Assigned J z w.finish ∧ Launched J bank w ∧
        t.heap=setField s.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)) ∧
        read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) := by
  let tip := tipOf (xs (!g)) left
  let res := selected (xs g) tip left lo hi
  have data (c : Cell) (m : c∈tip) : HasPayload s.heap c := by
    apply Chain.hasPayload (threads _).cells
    cases left;exact List.mem_of_mem_getLast? m;exact List.mem_of_mem_head? m
  obtain ⟨u,act,heap,port,regs⟩ := accepted_probe s left (xs g) tip lo hi (oriented_sort (pts g) true)
    (fun a m => Chain.hasPayload (threads g).cells m) data cur tip_ nil_ zero gl gh lv hv
  have probe_ := (Script.sound _ 5 act).1
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have nilU := (regs 5 (by unfold probeSafe compareSafe triSafe;decide)).trans nil_
  change Ports u res at port
  cases val : res with
  | none =>
    have stop : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,port.1,val,nilU,word]
    have last := Routine.branch_runs (P:=Routine.skip R F) (Q:=launch g left) stop (Routine.skip_runs u)
    have absent : requested g left J lo hi=none := by
      cases event : requested g left J lo hi with
      | none => rfl
      | some z =>
        obtain ⟨c,a,b,src,hit,eq,active⟩ := (selected_iff J g left gp ex xs pts lo hi z).mp event
        rw [←eq] at active
        simp [res,tip,selected,src,hit,active] at val
    exact ⟨u,none,(Routine.seq_runs 5 probe_ last).mono (by simp [extra]) (by simp [size]),by simp [absent],fun _ => heap,by simp⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨c,src,filt⟩ := Option.bind_eq_some_iff.mp val
    obtain ⟨hit,ok⟩ := Option.filter_eq_some_iff.mp filt
    have event := (selected_iff J g left gp ex xs pts lo hi (tagged left a b c)).mpr ⟨c,a,b,src,hit,rfl,of_decide_eq_true ok⟩
    have go : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,port.1,val,nilU,word]
    obtain ⟨pa,pb⟩ := port.2 _ _ val
    have pt : u.reg 36=.ptr c.addr := by change tip=some c at src;change s.reg 36=word tip at tip_;simpa [src,word] using (regs 36 (by unfold probeSafe compareSafe triSafe;decide)).trans tip_
    have heads (i f : Bool) := regs (headReg i f) (by unfold probeSafe compareSafe triSafe;cases i <;> cases f <;> decide)
    have keep (i) : SavedRows u i (xs i) (bank i) := let r := saved i
      ⟨r.fits,r.live,r.sep,fun f => heap ▸ r.rows f,fun f => (heads i f).trans (r.heads f)⟩
    have header_ (i) := (regs (header i) (by unfold probeSafe compareSafe triSafe;cases i <;> decide)).trans (headers i)
    obtain ⟨t,w,assigned,origin,call,wrote,link⟩ := launch_run u J g left gp.triples xs roots (heap ▸ threads) pts header_ bank keep
      loc (heap ▸ lookup) (heap ▸ alive) a b c src hit pa pb pt
    have last := Routine.branch_runs (P:=Routine.skip R F) (Q:=launch g left) go call
    refine ⟨t,some w,(Routine.seq_runs 5 probe_ last).mono (by simp [extra];omega) (by simp [size]),by simp [event],by simp,?_⟩
    intro y m;obtain rfl := Option.some.inj m
    exact ⟨_,event,assigned,origin,heap ▸ wrote,link⟩

end DCH.Merger.Physical.BridgeCode.RayScan

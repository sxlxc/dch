module

public import DCH.Merger.Machine.BridgeRayFacing

/-! A genuine directed side event launches the native bridge search from
the endpoint and its opposite supporting edge. The call also covers a
missing side event without writing any public handle. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def issued (J : Inputs) (g left : Bool) := sideHit (UpperChain (J.side g).toFinset) (UpperChain (J.side (!g)).toFinset) left

theorem identifies (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (ex : exclusive J)
    (xs : Bool→List Cell) (pts : ∀ d,(xs d).map Cell.point=UpperChain (J.side d).toFinset) (z : Tagged) :
    issued J g left=some z ↔ ∃ tip a b,tipOf (xs (!g)) left=some tip ∧ found (xs g) tip=some (a,b) ∧ tagged left a b tip=z := by
  have dis : Disjoint (J.side g).toFinset (J.side (!g)).toFinset := by cases g;exact ex;exact ex.symm
  cases src : tipOf (xs (!g)) left with
  | none =>
    have ends : endpoint (UpperChain (J.side (!g)).toFinset) left=none := by rw [←tip_point (pts _) left,src];rfl
    simp [issued,sideHit,ends]
  | some tip =>
    have ends : endpoint (UpperChain (J.side (!g)).toFinset) left=some tip.point := by rw [←tip_point (pts _) left,src];rfl
    simpa only [Option.some.injEq,exists_and_left,exists_eq_left',issued] using (found_iff ((side_union J g).symm ▸ gp) dis _ (pts g) left tip ends z).symm

def launch (g left : Bool) : Routine R F := .seq 5 ((arrange g left).code 5) findAndInstall
def dispatch (g left : Bool) : Routine R F := .seq 5 (probe g left) (.branch (.equal 18 5) (.skip R F) (launch g left))
def extra (g left : Bool) (e : Option ExecutedSearch) := (e.map (fun w => (arrange g left).cost+1+searchCost w.departed.length)).getD 0

theorem launch_run (s : Mem) (J : Inputs) (g left : Bool) (gp : NoThreeCollinear J.points)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (pts : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset) (headers : ∀ g,s.reg (header g)=.ptr (roots g))
    (bank : Bool→List Saved) (saved : ∀ d,SavedRows s d (xs d) (bank d))
    (loc : Point→ℕ) (lookup : ∀ g,∀ c∈xs g,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ g,∀ c∈xs g,loc c.point∈s.heap.keys) (a b tip : Cell) (end_ : tipOf (xs (!g)) left=some tip)
    (hit : found (xs g) tip=some (a,b)) (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) (pt : s.reg 36=.ptr tip.addr) :
    ∃ (t : Mem) (w : ExecutedSearch),Assigned J (tagged left a b tip) w.finish ∧ Launched J bank w ∧
      (launch g left).Runs s t ((arrange g left).cost+1+searchCost w.departed.length) s.size ∧
      t.heap=setField s.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)) ∧ read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) := by
  let rev := direction g left
  obtain ⟨l,r,ass,ls,rt,ev⟩ := ray_facing J g left (pts _) (pts _) end_ hit
  obtain ⟨u,route,heap,p1,p2,heads,banks⟩ := arrange_exec s g left a b tip pa pb pt
  have lf : routed rev false=rev := by cases rev <;> rfl
  have rf : routed rev true=(!rev) := by cases rev <;> rfl
  have headerL : u.reg 16=.ptr (roots rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (heads false).trans (headers (routed rev false))
  have headerR : u.reg 17=.ptr (roots (!rev)) := by simpa only [rf,show header true=(17:Reg) from rfl] using (heads true).trans (headers (routed rev true))
  have moved (i : Bool) : SavedRows u i (xs (routed rev i)) (bank (routed rev i)) := let h := saved (routed rev i)
    ⟨h.fits,h.live,h.sep,fun f => heap ▸ h.rows f,fun f => (banks i f).trans (h.heads f)⟩
  have both := (bracket_sound _ _ (Option.filter_eq_some_iff.mp hit).1).1.members
  have tipMem : tip∈xs (!g) := by cases left;exact List.mem_of_mem_getLast? end_;exact List.mem_of_mem_head? end_
  have lo : first a tip left∈xs rev := by cases left;exact tipMem;exact both.1
  have hi : last b tip left∈xs (!rev) := by cases left;simpa only [rev,direction,Bool.false_eq_true,ite_false,Bool.not_not,last] using both.2;exact tipMem
  obtain ⟨preA,postA,cutA⟩ := List.append_of_mem lo
  obtain ⟨preB,postB,cutB⟩ := List.append_of_mem hi
  have adj := (side_union J rev).symm ▸ ass.1
  obtain ⟨w,t,fin,_,run,wrote,link,origin⟩ := installed_event_origin ev adj ls rt ((side_union J rev).symm ▸ gp) u loc
    (cutA ▸ heap ▸ threads rev) (cutB ▸ heap ▸ threads (!rev)) (cutA ▸ pts rev) (cutB ▸ pts (!rev))
    (by simpa only [lf,cutA] using moved false) (by simpa only [rf,cutB] using moved true)
    p1 p2 headerL headerR (cutA ▸ heap ▸ lookup rev) (cutB ▸ heap ▸ lookup (!rev)) (cutB ▸ heap ▸ alive (!rev))
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨t,w,fin ▸ ass,⟨rev,(first a tip left).point,(last b tip left).point,origin,fin ▸ ev,fin ▸ ls,fin ▸ rt⟩,
    (Routine.seq_runs 5 (Script.sound _ 5 route).1 run).mono le_rfl (by simp [size]),fin ▸ heap ▸ wrote,fin ▸ link⟩

theorem dispatch_run (s : Mem) (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (ex : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (pts : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset) (headers : ∀ g,s.reg (header g)=.ptr (roots g))
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (bank : Bool→List Saved) (saved : ∀ d,SavedRows s d (xs d) (bank d))
    (loc : Point→ℕ) (lookup : ∀ g,∀ c∈xs g,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ g,∀ c∈xs g,loc c.point∈s.heap.keys) :
    ∃ (t : Mem) (e : Option ExecutedSearch),
      (dispatch g left).Runs s t (overhead g left+scanTime (xs g) (xs (!g)) left+2+extra g left e) s.size ∧
      e.isSome=(issued J g left).isSome ∧ (e=none → t.heap=s.heap) ∧
      ∀ w∈e,∃ z,issued J g left=some z ∧ Assigned J z w.finish ∧ Launched J bank w ∧
        t.heap=setField s.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)) ∧ read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) := by
  obtain ⟨u,probe_,heap,ports,ray,regs⟩ := probe_run s g left xs roots threads headers nul zero
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have nilU := (regs 5 (by unfold held frame triSafe safe;decide)).trans nul
  cases res : report (xs g) (xs (!g)) left with
  | none =>
    have stop : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,ports.1,res,nilU,word]
    have last := Routine.branch_runs (P:=Routine.skip R F) (Q:=launch g left) stop (Routine.skip_runs u)
    have absent : issued J g left=none := by
      cases event : issued J g left with
      | none => rfl
      | some z =>
        obtain ⟨tip,a,b,src,hit,_⟩ := (identifies J g left gp ex xs pts z).mp event
        simp [report,src,hit] at res
    exact ⟨u,none,(Routine.seq_runs 5 probe_ last).mono (by simp [extra]) (by simp [size]),by simp [absent],fun _ => heap,by simp⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨tip,src,hit⟩ := Option.bind_eq_some_iff.mp res
    have go : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,ports.1,res,nilU,word]
    obtain ⟨pa,pb⟩ := ports.2 _ _ res
    have pt : u.reg 36=.ptr tip.addr := by simpa [src,word] using ray
    have heads (i f : Bool) := regs (headReg i f) (by unfold held frame triSafe safe;cases i <;> cases f <;> decide)
    have keep (i) : SavedRows u i (xs i) (bank i) := let r := saved i
      ⟨r.fits,r.live,r.sep,fun f => heap ▸ r.rows f,fun f => (heads i f).trans (r.heads f)⟩
    have header_ (i) := (regs (header i) (by unfold held frame triSafe safe;cases i <;> decide)).trans (headers i)
    obtain ⟨t,w,assigned,origin,call,wrote,link⟩ := launch_run u J g left gp.triples xs roots (heap ▸ threads) pts header_ bank keep
      loc (heap ▸ lookup) (heap ▸ alive) a b tip src hit pa pb pt
    have event := (identifies J g left gp ex xs pts (tagged left a b tip)).mpr ⟨tip,a,b,src,hit,rfl⟩
    have last := Routine.branch_runs (P:=Routine.skip R F) (Q:=launch g left) go call
    refine ⟨t,some w,(Routine.seq_runs 5 probe_ last).mono (by simp [extra];omega) (by simp [size]),by simp [event],by simp,?_⟩
    intro e m;obtain rfl := Option.some.inj m
    exact ⟨_,event,assigned,origin,heap ▸ wrote,link⟩

end DCH.Merger.Physical.BridgeCode.RayScan

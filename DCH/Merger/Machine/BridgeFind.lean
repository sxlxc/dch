module

public import DCH.Merger.Machine.BridgeEventRows

/-! At a genuine crossing or separator gap, FindBridge searches the
physical source threads and writes the correct incoming stable locator
at the right endpoint. Nothing beyond the four bypass lists, their
bounded length, the two header pointers and two facing pointers is
passed to the finite program. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

theorem FacingRow.first {h S q} (v : FacingRow h S false q) : read h v.root 1=some (.ptr (atCell v.xs 0).addr) := by
  have rd := v.thread.forward.1
  cases x : v.xs with
  | nil => exact (v.ne x).elim
  | cons a as => simpa [x,nextAt,atCell] using rd

theorem FacingRow.last {h S q} (v : FacingRow h S true q) : read h v.root 8=some (.ptr (atCell v.xs (v.xs.length-1)).addr) := by
  have rd := v.thread.backward.1
  have last_ := List.getLast?_eq_some_getLast v.ne
  have elem : atCell v.xs (v.xs.length-1)=v.xs.getLast v.ne := by
    unfold atCell;rw [←List.getLast?_eq_getElem?,last_];rfl
  simpa [nextAt,List.getLast?_append_of_ne_nil v.extra v.ne,last_,elem] using rd

theorem ExecutedEnd {e : ExecutedSearch} : e.result.final.Valid e.A.length e.B.length e.gi e.gj := by
  have finish {w r} (n : ℕ) (v : w.Valid e.A.length e.B.length e.gi e.gj) (ev : bridgeLoop e.A e.B e.z e.jumps n w=some r) :
      r.final.Valid e.A.length e.B.length e.gi e.gj := by
    induction n generalizing w r with
    | zero => simp [bridgeLoop] at ev
    | succ n ih =>
      rw [bridgeLoop] at ev
      cases h : (direction (e.A.node w.left.atIndex) (e.B.node w.right.atIndex) e.z).step with
      | none => simp [h] at ev;subst r;exact v
      | some k =>
        obtain ⟨b,f⟩ := k
        have next := (w.move_spec v b f e.jumps (search_step_towards e.A e.B e.left e.right e.goal v h)).1
        cases k : bridgeLoop e.A e.B e.z e.jumps n (w.move b f e.jumps) with
        | none => simp [h,k] at ev
        | some u => simp [h,k] at ev;subst r;exact ih (r:=u) next k
  exact finish _ e.valid e.result_spec.1

/-- The rows named by the replacement's bounded bypass table, and the
four head registers. Both are ordinary heap representation assertions. -/
structure Ports {h : Storage} {S T a b} (L : FacingRow h S false a) (R : FacingRow h T true b) (s : Mem) (j : Bypasses) where
  lt : Tables L.tape j
  rt : Tables R.tape j
  ldir : ∀ f,Directory h (lt.arcs f)
  rdir : ∀ f,Directory h (rt.arcs f)
  lhead : ∀ f,s.reg (headReg false f)=firstArc (lt.arcs f)
  rhead : ∀ f,s.reg (headReg true f)=firstArc (rt.arcs f)
  lptr : s.reg 0=.ptr L.base
  rptr : s.reg 1=.ptr R.base
  lroot : s.reg 16=.ptr L.root
  rroot : s.reg 17=.ptr R.root

/-- The exact facing chains and jump lookups used by the machine walk. -/
structure Origin (e : ExecutedSearch) (S T : Finset Point) (a b : Point) (j : Bypasses) : Prop where
  plan : ∃ p : Plan (chainL S a) (chainR T b) ((a.1+b.1)/2), e=p.execution j
  leftTip : ((chainL S a).node ((chainL S a).length-1)).point=a
  rightTip : ((chainR T b).node 0).point=b

theorem event_find_contacts {S T : Finset Point} {a b l r : Point} (av : a∈upperVertices S) (bv : b∈upperVertices T)
    (apart : a.1<b.1) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (enclL : l.1≤a.1) (enclR : b.1≤r.1) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    (L : FacingRow s.heap S false a) (R : FacingRow s.heap T true b) (j : Bypasses) (port : Ports L R s j)
    (loc : Point→ℕ) (left : ∀ q∈L.xs,read s.heap q.addr 2=some (.ptr (loc q.point)))
    (right : ∀ q∈R.xs,read s.heap q.addr 2=some (.ptr (loc q.point))) (live : ∀ q∈R.xs,loc q.point∈s.heap.keys) :
    ∃ (e : ExecutedSearch) (u : Mem),e.jumps=j ∧ e.finish=(l,r) ∧ e.z=(a.1+b.1)/2 ∧
      findAndInstall.Runs s u (setup.cost+1+walkBudget (e.departed.length+1)+1+install.cost) s.size ∧
      u.heap=setField s.heap (loc r) 5 (.ptr (loc l)) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) ∧
      (∀ i,(e.A.node i).point=((chainL S a).node i).point) ∧ (∀ i,(e.B.node i).point=((chainR T b).node i).point) ∧ Origin e S T a b j ∧
      ∃ lc∈L.xs,∃ rc∈R.xs,lc.point=l ∧ rc.point=r ∧ u.reg 0=.ptr lc.addr ∧ u.reg 1=.ptr rc.addr := by
  obtain ⟨p,tipL,tipR,res⟩ := event_plan av bv apart edge ls rt enclL enclR
  let e := p.execution j
  let P : Layout e := ⟨L.tape,R.tape,port.lt,port.rt⟩
  obtain ⟨vl,lc,lg,lenL⟩ := L.data
  obtain ⟨vr,rc,rg,lenR⟩ := R.data
  have llen : e.A.length=L.xs.length := lenL
  have rlen : e.B.length=R.xs.length := lenR
  have faceL : (P.l.cell e.start.left.atIndex).addr=L.base := by change (L.tape.cell (e.A.length-1)).addr=_;rw [lc,llen];exact L.tip
  have faceR : (P.r.cell e.start.right.atIndex).addr=R.base := by change (R.tape.cell 0).addr=_;rw [rc];exact R.tip
  have ax : (P.l.cell e.start.left.atIndex).point=a := (P.l.position (e.valid.1.2.trans_le e.valid.2.2.1)).trans tipL
  have bx : (P.r.cell e.start.right.atIndex).point=b := (P.r.position (e.valid.2.2.2.1.2.trans_le e.valid.2.2.2.2.2)).trans tipR
  have rows : P.Rows s.heap := ⟨vl,vr,port.ldir,port.rdir⟩
  have E : P.Event s := ⟨faceL ▸ port.lptr,faceR ▸ port.rptr,faceL ▸ lg,faceR ▸ rg,rfl,rfl,
    ⟨L.root,port.lroot,by change read _ _ 1=some (.ptr (L.tape.cell 0).addr);rw [lc];exact L.first⟩,
    ⟨R.root,port.rroot,by change read _ _ 8=some (.ptr (R.tape.cell (e.B.length-1)).addr);rw [rc,rlen];exact R.last⟩,
    by rw [ax,bx];change 2*((a.1+b.1)/2)=_;ring,port.lhead,port.rhead⟩
  have lm (i) (hi : i<e.A.length) : P.l.cell i∈L.xs := by change L.tape.cell i∈_;rw [lc,atCell_eq (llen ▸ hi)];exact List.getElem_mem ..
  have rm (i) (hi : i<e.B.length) : P.r.cell i∈R.xs := by change R.tape.cell i∈_;rw [rc,atCell_eq (rlen ▸ hi)];exact List.getElem_mem ..
  obtain ⟨u,run,out,_,leftPort,rightPort⟩ := P.install_runs rows E loc (fun i hi => left _ (lm i hi)) (fun i hi => right _ (rm i hi)) (fun i hi => live _ (rm i hi))
  obtain ⟨finish,exact_⟩ := res j
  have real := exact_ gp
  have valid := ExecutedEnd (e:=e)
  have lEq := (P.l.position (valid.1.2.trans_le valid.2.2.1)).trans (congrArg Prod.fst real)
  have end_ := valid.2.2.2.1.2.trans_le valid.2.2.2.2.2
  have rEq := (P.r.position end_).trans (congrArg Prod.snd real)
  rw [lEq,rEq] at out
  have alive := live _ (rm _ end_)
  rw [rEq] at alive
  exact ⟨e,u,rfl,finish,rfl,run,out,by rw [out,set_read alive];simp,fun _ => rfl,fun _ => rfl,⟨⟨p,rfl⟩,tipL,tipR⟩,
    _,lm _ (valid.1.2.trans_le valid.2.2.1),_,rm _ end_,lEq,rEq,leftPort,rightPort⟩

theorem event_find {S T : Finset Point} {a b l r : Point} (av : a∈upperVertices S) (bv : b∈upperVertices T)
    (apart : a.1<b.1) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (enclL : l.1≤a.1) (enclR : b.1≤r.1) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    (L : FacingRow s.heap S false a) (R : FacingRow s.heap T true b) (j : Bypasses) (port : Ports L R s j)
    (loc : Point→ℕ) (left : ∀ q∈L.xs,read s.heap q.addr 2=some (.ptr (loc q.point)))
    (right : ∀ q∈R.xs,read s.heap q.addr 2=some (.ptr (loc q.point))) (live : ∀ q∈R.xs,loc q.point∈s.heap.keys) :
    ∃ (e : ExecutedSearch) (u : Mem),e.jumps=j ∧ e.finish=(l,r) ∧ e.z=(a.1+b.1)/2 ∧
      findAndInstall.Runs s u (setup.cost+1+walkBudget (e.departed.length+1)+1+install.cost) s.size ∧
      u.heap=setField s.heap (loc r) 5 (.ptr (loc l)) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) ∧
      (∀ i,(e.A.node i).point=((chainL S a).node i).point) ∧ (∀ i,(e.B.node i).point=((chainR T b).node i).point) ∧ Origin e S T a b j := by
  obtain ⟨e,u,jumps,finish,x,run,heap,link,cells,cells',origin,_⟩ :=
    event_find_contacts av bv apart edge ls rt enclL enclR gp s L R j port loc left right live
  exact ⟨e,u,jumps,finish,x,run,heap,link,cells,cells',origin⟩

end DCH.Merger.Physical.BridgeCode

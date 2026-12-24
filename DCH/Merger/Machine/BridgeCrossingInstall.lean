module

public import DCH.Merger.Machine.BridgeCrossingRoute
public import DCH.Merger.Machine.CertificateSweep
public import DCH.Merger.CertificateEventDelta

/-! A published finite crossing starts a physical bridge search without a
supplied orientation, contact or union edge. Its four original source-shell
references determine the routed views and the public predecessor write. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay Set CertificateEventDelta
open scoped Classical

def install : Routine R F := .seq 5 (prepare.code 5) findAndInstall

private theorem ordered {S T : Finset Point} {a b c d q : Point}
    (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (ax : q.1∈Ioo a.1 b.1) (cx : q.1∈Ioo c.1 d.1)
    (ay : q.2=edgeHeight a b q.1) (cy : q.2=edgeHeight c d q.1)
    (sl : edgeSlope a b<edgeSlope c d) :
    ∃ l r, Adjacent (upperVertices (S∪T : Finset Point)) l r ∧ l∈S ∧ r∈T ∧
      q.1∈Ioo l.1 r.1 ∧ BridgeEvent S T l r a d := by
  obtain ⟨l,r,edge,ls,rt,la,dr,_,_⟩ := transverse_sources ab cd ax cx ay cy sl
  exact ⟨l,r,edge,ls,rt,⟨la.trans_lt ax.1,cx.2.trans_le dr⟩,.transverse b c q ab cd ax cx ay cy sl ⟨la.trans_lt ax.1,cx.2.trans_le dr⟩⟩

theorem source_adj {S : Finset Point} {xs : List Cell} {a b : Cell}
    (points : xs.map Cell.point=UpperChain S) (src : Sweep.SourceEdge xs a b) (lt : a.point.1<b.point.1) :
    Adjacent (upperVertices S) a.point b.point := by
  have e : (⟨a.point,b.point⟩ : Edge)∈edges (UpperChain S) := by simpa only [Sweep.model,points] using src.edge
  obtain ⟨_,eq|adj⟩ := edge_shape (upperChain_increasing S) e
  · exact (lt.ne (congrArg Prod.fst eq)).elim
  · simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj

def tagAt (p : Proposal) (x : ℝ) := finiteTag (x,edgeHeight p.a.point p.b.point x)

theorem geometry (J : Inputs) (ex : exclusive J) (p : Proposal) (x : ℝ) (m : p.edges.Meets x)
    (xs : Bool→List Cell) (points : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset)
    (source : Sweep.SourcePair (xs false) (xs true) p) :
    let rev := order p
    ∃ l r, Assigned J (tagAt p x) (l,r) ∧
      l∈(J.side rev).toFinset ∧ r∈(J.side (!rev)).toFinset ∧
      BridgeEvent (J.side rev).toFinset (J.side (!rev)).toFinset l r (first p rev).point (last p rev).point := by
  obtain ⟨⟨ax,bx⟩,height,diff⟩ := m
  change x∈Ioo p.a.point.1 p.b.point.1 at ax
  change x∈Ioo p.c.point.1 p.d.point.1 at bx
  change edgeHeight p.a.point p.b.point x=edgeHeight p.c.point p.d.point x at height
  change edgeSlope p.a.point p.b.point≠edgeSlope p.c.point p.d.point at diff
  have al := ax.1.trans ax.2
  have cl := bx.1.trans bx.2
  have aa := source_adj (points false) source.left al
  have bb := source_adj (points true) source.right cl
  have sign : p.edges.det<0 ↔ edgeSlope p.a.point p.b.point<edgeSlope p.c.point p.d.point := by
    rw [edgeSlope,edgeSlope,div_lt_div_iff₀ (sub_pos.mpr al) (sub_pos.mpr cl)]
    exact sub_neg
  let q : Point := (x,edgeHeight p.a.point p.b.point x)
  by_cases neg : p.edges.det<0
  · obtain ⟨l,r,edge,ls,rt,span,ev⟩ := ordered (q:=q) aa bb ax bx rfl height (sign.mp neg)
    have mix : Mixed J.left.toFinset J.right.toFinset l r := .inl ⟨ls,Finset.disjoint_left.mp ex ls,rt,Finset.disjoint_right.mp ex rt⟩
    simpa only [order,decide_eq_false neg.not_ge,first,last,Bool.false_eq_true,ite_false,Bool.not_false] using
      (show ∃ l r,Assigned J (tagAt p x) (l,r) ∧ l∈(J.side false).toFinset ∧ r∈(J.side true).toFinset ∧
        BridgeEvent (J.side false).toFinset (J.side true).toFinset l r p.a.point p.d.point from
        ⟨l,r,⟨side_union J false ▸ edge,span,mix⟩,ls,rt,ev⟩)
  · have slope := lt_of_le_of_ne (le_of_not_gt (fun less => neg (sign.mpr less))) diff.symm
    obtain ⟨l,r,edge,ls,rt,span,ev⟩ := ordered (q:=q) bb aa bx ax height rfl slope
    have mix : Mixed J.left.toFinset J.right.toFinset l r := .inr ⟨ls,Finset.disjoint_right.mp ex ls,rt,Finset.disjoint_left.mp ex rt⟩
    simpa only [order,decide_eq_true (le_of_not_gt neg),first,last,ite_true,Bool.not_true] using
      (show ∃ l r,Assigned J (tagAt p x) (l,r) ∧ l∈(J.side true).toFinset ∧ r∈(J.side false).toFinset ∧
        BridgeEvent (J.side true).toFinset (J.side false).toFinset l r p.c.point p.b.point from
        ⟨l,r,⟨side_union J true ▸ edge,span,mix⟩,ls,rt,ev⟩)

theorem install_run (s : Mem) (J : Inputs) (gp : NoThreeCollinear J.points) (ex : exclusive J)
    (p : Proposal) (stored : p.Stored s.heap) (row : s.reg 36=.ptr p.row) (zero : s.reg 19=.scalar 0)
    (x : ℝ) (meet : p.edges.Meets x) (xs : Bool→List Cell) (root : Bool→ℕ)
    (sources : ∀ g,Thread s.heap (root g) (xs g)) (points : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset)
    (source : Sweep.SourcePair (xs false) (xs true) p) (headers : ∀ g,s.reg (header g)=.ptr (root g))
    (bank : Bool→List Saved) (saved : ∀ g,SavedRows s g (xs g) (bank g))
    (loc : Point→ℕ) (lookup : ∀ g,∀ c∈xs g,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ g,∀ c∈xs g,loc c.point∈s.heap.keys) :
    ∃ (t : Mem) (w : ExecutedSearch),Assigned J (tagAt p x) w.finish ∧ Launched J bank w ∧
      install.Runs s t (prepare.cost+1+searchCost w.departed.length) s.size ∧
      t.heap=setField s.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)) ∧
      read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) := by
  let rev := order p
  obtain ⟨l,r,ass,ls,rt,ev⟩ := geometry J ex p x meet xs points source
  obtain ⟨u,prep,ports⟩ := prepare_exec s p stored row zero
  have lf : routed rev false=rev := by cases rev <;> rfl
  have rf : routed rev true=(!rev) := by cases rev <;> rfl
  have lh : u.reg 16=.ptr (root rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (ports.headers false).trans (headers (routed rev false))
  have rh : u.reg 17=.ptr (root (!rev)) := by simpa only [rf,show header true=(17:Reg) from rfl] using (ports.headers true).trans (headers (routed rev true))
  have moved (g : Bool) : SavedRows u g (xs (routed rev g)) (bank (routed rev g)) :=
    let h := saved (routed rev g)
    ⟨h.fits,h.live,h.sep,fun f => ports.heap ▸ h.rows f,fun f => (ports.heads g f).trans (h.heads f)⟩
  have a : first p rev∈xs rev := by cases rev;exact source.left.members.1;exact source.right.members.1
  have b : last p rev∈xs (!rev) := by cases rev;exact source.right.members.2;exact source.left.members.2
  obtain ⟨preA,postA,cutA⟩ := List.append_of_mem a
  obtain ⟨preB,postB,cutB⟩ := List.append_of_mem b
  have adj := (side_union J rev).symm ▸ ass.1
  obtain ⟨w,t,fin,_,run,heap,link,origin⟩ := installed_event_origin ev adj ls rt ((side_union J rev).symm ▸ gp) u loc
    (cutA ▸ ports.heap ▸ sources rev) (cutB ▸ ports.heap ▸ sources (!rev)) (cutA ▸ points rev) (cutB ▸ points (!rev))
    (by simpa only [lf,cutA] using moved false) (by simpa only [rf,cutB] using moved true)
    ports.left ports.right lh rh (cutA ▸ ports.heap ▸ lookup rev) (cutB ▸ ports.heap ▸ lookup (!rev)) (cutB ▸ ports.heap ▸ alive (!rev))
  have size : u.size=s.size := congrArg (fun h => h.keys.card) ports.heap
  exact ⟨t,w,fin ▸ ass,⟨rev,(first p rev).point,(last p rev).point,origin,fin ▸ ev,fin ▸ ls,fin ▸ rt⟩,
    (Routine.seq_runs 5 (Script.sound _ 5 prep).1 run).mono le_rfl (by simp [size]),fin ▸ ports.heap ▸ heap,fin ▸ link⟩

end DCH.Merger.Physical.BridgeCode.CrossingRoute

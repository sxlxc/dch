module

public import DCH.Merger.Machine.BridgeRayProbe

/-! A detected left- or right-end ray determines a particular mixed edge
and two facing starts. The half-open endpoint conventions also distinguish
the two rays belonging to a singleton source. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay Set
open scoped Classical

def direction (g left : Bool) := if left then g else !g
def first (a tip : Cell) (left : Bool) := if left then a else tip
def last (b tip : Cell) (left : Bool) := if left then tip else b

private theorem mixed_of {J : Inputs} {g : Bool} {l r : Point}
    (ls : l∈(J.side g).toFinset) (notL : l∉(J.side (!g)).toFinset)
    (rt : r∈(J.side (!g)).toFinset) (notR : r∉(J.side g).toFinset) : Mixed J.left.toFinset J.right.toFinset l r := by
  cases g;exact .inl ⟨ls,notL,rt,notR⟩;exact .inr ⟨ls,notL,rt,notR⟩

theorem tip_point {xs : List Cell} {T : Finset Point} (points : xs.map Cell.point=UpperChain T) (left : Bool) :
    (tipOf xs left).map Cell.point=endpoint (UpperChain T) left := by
  rw [←points];cases left <;> simp [tipOf,endpoint]

theorem ray_facing (J : Inputs) (g left : Bool) {xs ys : List Cell}
    (pts : xs.map Cell.point=UpperChain (J.side g).toFinset) (qts : ys.map Cell.point=UpperChain (J.side (!g)).toFinset)
    {a b tip : Cell} (end_ : tipOf ys left=some tip) (hit : found xs tip=some (a,b)) :
    let rev := direction g left
    ∃ l r,Assigned J (tagged left a b tip) (l,r) ∧ l∈(J.side rev).toFinset ∧ r∈(J.side (!rev)).toFinset ∧
      BridgeEvent (J.side rev).toFinset (J.side (!rev)).toFinset l r (first a tip left).point (last b tip left).point := by
  obtain ⟨br,up⟩ := Option.filter_eq_some_iff.mp hit
  obtain ⟨pair,in_⟩ := bracket_sound xs tip.point.1 br
  have edge := CrossingRoute.source_adj pts pair (in_.1.trans in_.2)
  have low : roof (UpperChain (J.side g).toFinset) tip.point.1<tip.point.2 :=
    edge_roof edge ⟨in_.1.le,in_.2.le⟩ ▸ (above_iff in_).mp (of_decide_eq_true up)
  have out : tip.point∉upperClosure (J.side g).toFinset := fun m => low.not_ge (closure_iff_roof.mp m).2
  have endpoint_ : endpoint (UpperChain (J.side (!g)).toFinset) left=some tip.point := by rw [←tip_point qts left,end_];rfl
  obtain ⟨point,ext⟩ := (endpoint_spec ..).mp endpoint_
  cases left
  · obtain ⟨⟨l,r⟩,⟨adj,before,after_,ls,x,rt,y⟩,_⟩ :=
      right_end_crossing_bridge (upperVertices_subset _ point) ext ⟨b.point,upperVertices_subset _ edge.2.1,in_.2⟩ out
    have rev : Mixed J.left.toFinset J.right.toFinset l r := by
      apply mixed_of (g:=!g) ls <;> simpa only [Bool.not_not] using ‹_›
    simpa only [direction,Bool.false_eq_true,ite_false,Bool.not_not,first,last] using
      (show ∃ l r,Assigned J (tagged false a b tip) (l,r) ∧ l∈(J.side (!g)).toFinset ∧ r∈(J.side g).toFinset ∧
        BridgeEvent (J.side (!g)).toFinset (J.side g).toFinset l r tip.point b.point from
        ⟨l,r,⟨side_union J g ▸ adj,⟨before,after_⟩,rev⟩,ls,rt,.rightRay a.point edge in_ point out ext ⟨before,after_⟩⟩)
  · obtain ⟨⟨l,r⟩,⟨adj,before,after_,ls,x,rt,y⟩,_⟩ :=
      left_end_crossing_bridge (upperVertices_subset _ point) ext ⟨a.point,upperVertices_subset _ edge.1,in_.1⟩ out
    exact ⟨l,r,⟨side_union J g ▸ adj,⟨before,after_⟩,mixed_of ls x rt y⟩,ls,rt,.leftRay b.point edge in_ point out ext ⟨before,after_⟩⟩

def pickPorts (left : Bool) : Code := .seq (assign (.copy (if left then 22 else 36) 0))
  (assign (.copy (if left then 36 else 23) 1))
def arrange (g left : Bool) : Code :=
  .seq (if direction g left then exchangeSources else .skip) (pickPorts left)

theorem arrange_exec_held (s : Mem) (g left : Bool) (a b tip : Cell)
    (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) (pt : s.reg 36=.ptr tip.addr) :
    let rev := direction g left
    ∃ t,(arrange g left).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=.ptr (first a tip left).addr ∧ t.reg 1=.ptr (last b tip left).addr ∧
      (∀ i,t.reg (header i)=s.reg (header (routed rev i))) ∧ (∀ i f,t.reg (headReg i f)=s.reg (headReg (routed rev i) f)) ∧
      ∀ k : Reg,k∉[0,1,16,17,24,25,26,27,44] → t.reg k=s.reg k := by
  let rev := direction g left
  obtain ⟨u,run,heap,hdr,bank,aa,bb,tt,other⟩ : ∃ u, (if rev then exchangeSources else .skip).exec s=some u ∧ u.heap=s.heap ∧
      (∀ i,u.reg (header i)=s.reg (header (routed rev i))) ∧ (∀ i f,u.reg (headReg i f)=s.reg (headReg (routed rev i) f)) ∧
      u.reg 22=.ptr a.addr ∧ u.reg 23=.ptr b.addr ∧ u.reg 36=.ptr tip.addr ∧ (∀ k : Reg,k∉[16,17,24,25,26,27,44] → u.reg k=s.reg k) := by
    cases order : rev with
    | false => exact ⟨s,rfl,rfl,fun _ => rfl,fun _ _ => rfl,pa,pb,pt,fun _ _ => rfl⟩
    | true =>
      obtain ⟨u,ex,orientation,frame⟩ := exchange_sources_frame s
      exact ⟨u,ex,orientation.heap,orientation.sources,orientation.bypasses,(frame 22 (by decide)).trans pa,
        (frame 23 (by decide)).trans pb,(frame 36 (by decide)).trans pt,frame⟩
  let t := (u.put 0 (.ptr (first a tip left).addr)).put 1 (.ptr (last b tip left).addr)
  have load_ : (pickPorts left).exec u=some t := by
    cases left <;> simp [pickPorts,Script.exec,assign,Atom.exec,Assignment.eval,t,aa,bb,tt,Store.put,first,last]
  have held (k : Reg) (h : k≠0) (q : k≠1) : t.reg k=u.reg k := (Function.update_of_ne q ..).trans (Function.update_of_ne h ..)
  have call : (arrange g left).exec s=some t := by
    change (Script.seq (if rev then exchangeSources else .skip) (pickPorts left)).exec s=some t
    rw [Script.exec,run,Option.bind_some,load_]
  refine ⟨t,call,heap,rfl,rfl,
    fun i => (held _ (by cases i <;> decide) (by cases i <;> decide)).trans (hdr i),
    fun i f => (held _ (by cases i <;> cases f <;> decide) (by cases i <;> cases f <;> decide)).trans (bank i f),?_⟩
  intro k h;simp only [List.mem_cons,not_or] at h
  exact (held k h.1 h.2.1).trans (other k (by simpa only [List.mem_cons,not_or] using h.2.2))

theorem arrange_exec (s : Mem) (g left : Bool) (a b tip : Cell)
    (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) (pt : s.reg 36=.ptr tip.addr) :
    let rev := direction g left
    ∃ t,(arrange g left).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=.ptr (first a tip left).addr ∧ t.reg 1=.ptr (last b tip left).addr ∧
      (∀ i,t.reg (header i)=s.reg (header (routed rev i))) ∧ ∀ i f,t.reg (headReg i f)=s.reg (headReg (routed rev i) f) := by
  obtain ⟨t,run,heap,l,r,headers,heads,_⟩ := arrange_exec_held s g left a b tip pa pb pt
  exact ⟨t,run,heap,l,r,headers,heads⟩

end DCH.Merger.Physical.BridgeCode.RayScan

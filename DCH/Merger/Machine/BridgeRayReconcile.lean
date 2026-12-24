module

public import DCH.Merger.Machine.BridgeRayRegister

/-! Register a geometric ray directly from the source boundary. A missing
ray yields a null slot, a matching old ray keeps its locator, and a new
ray gets a fresh, exactly stamped equality record. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def registerHit (left : Bool) : Routine R F := .seq 5 (rayCoordinates.code 5) (.seq 5 ((matchOld left).code 5) ensure)
def reconcile (g left : Bool) : Routine R F := .seq 5 ((probeRay g left).code 5) <|
  .branch (.equal 18 5) ((assign (.clear 37) : Code).code 5) (registerHit left)
def registerCost (g left : Bool) := (probeRay g left).cost+rayCoordinates.cost+(matchOld left).cost+ensureCost+5
def directed (left : Bool) (r : RayRow) : Tagged := ⟨r.point,if left then .leftRay else .rightRay⟩

theorem agrees {p : Point} {e : Option RayRow} {x : RayRow} (m : x∈candidate p e) : x∈e ∧ x.point=p := by
  simpa [candidate,Option.mem_def,Option.filter_eq_some_iff] using m

theorem choose_member {p a b e} (m : e∈choose p a b) : e.point=p ∧ (e∈a ∨ e∈b) := by
  cases h : candidate p b with
  | none =>
    have z : e∈candidate p a := by simpa [choose,h] using m
    exact ⟨(agrees z).2,.inl (agrees z).1⟩
  | some z =>
    have eq : z=e := Option.some.inj (by simpa [choose,h] using m)
    subst e;exact ⟨(agrees h).2,.inr (agrees h).1⟩

theorem reconcile_ray (s : Mem) (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (dir : ℕ) (table : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (one two : Option RayRow)
    (ow : ∀e∈one,e.Stored s.heap) (tw : ∀e∈two,e.Stored s.heap)
    (oport : s.reg (if left then 7 else 6)=rowWord one) (tport : s.reg (if left then 9 else 8)=rowWord two) :
    ∃(t : Mem) (o : Option RayRow),(reconcile g left).Runs s t (registerCost g left) (s.size+1) ∧
      o.map (directed left)=issued J g left ∧ t.reg 37=rowWord o ∧ (∀e∈o,e.Stored t.heap) ∧
      (∀e∈o,∀x∈choose e.point one two,e=x) ∧
      (∀e∈o,choose e.point one two=none → e.addr=fresh s) ∧
      (∀j∈s.heap.keys,t.heap.lookup j=s.heap.lookup j) ∧
      t.size=s.size+(o.filter (fun e => (choose e.point one two).isNone)).isSome.toNat ∧
      t.reg 38=s.reg 38 := by
  obtain ⟨u,see,heap,found_,tip_,absent,keep⟩ := probe_result s J g left gp dis xs roots threads pts hdr dir table cache nil_ zero
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have nul := (keep 5 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans nil_
  have tableU := keep 38 (by unfold probeSafe compareSafe triSafe;decide) (by decide)
  have check := (Script.sound _ 5 see).1
  cases event : issued J g left with
  | none =>
    have done_ : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,absent.mpr event,nul]
    let t := u.put 37 .nil
    have clear_ : (assign (.clear 37) : Code).exec u=some t := rfl
    have call := Routine.seq_runs 5 check (Routine.branch_runs (Q:=registerHit left) done_ (Script.sound _ 5 clear_).1)
    exact ⟨t,none,call.mono (by have clearCost : (assign (.clear 37) : Code).cost=1 := rfl;unfold registerCost;omega) (by simp [size]),rfl,rfl,by simp,by simp,by simp,
      fun j _ => congrArg (Finmap.lookup j) heap,by have sz : t.size=u.size := rfl;rw [sz,size];rfl,tableU⟩
  | some z =>
    obtain ⟨tip,a,b,st,sb,tag⟩ := (identifies J g left gp dis xs pts z).mp event
    have yes : liveProbe (g:=g) (left:=left) xs=some (a,b) := by simp [liveProbe,st,sb]
    obtain ⟨pa,pb⟩ := found_.2 a b yes
    have taken : (Comparison.equal 18 5).target u=some false := by
      simp [Comparison.target,found_.1,yes,word,nul]
    have tipP : u.reg 36=.ptr tip.addr := by simpa [st,word] using tip_
    have inTip : tip∈xs (!g) := by cases left;exact List.mem_of_mem_getLast? st;exact List.mem_of_mem_head? st
    have hit := (Option.filter_eq_some_iff.mp sb).1
    have geom := bracket_sound (xs g) tip.point.1 hit
    obtain ⟨v,coords,hv,nx,ny,den,sv⟩ := ray_coordinates u a b tip pa pb tipP
      (heap ▸ Chain.hasPayload (threads g).cells geom.1.members.1) (heap ▸ Chain.hasPayload (threads g).cells geom.1.members.2)
      (heap ▸ Chain.hasPayload (threads _).cells inTip)
    have hv0 : v.heap=s.heap := hv.trans heap
    have opW : v.reg (if left then 7 else 6)=rowWord one := by
      cases left <;> exact (sv _ (by decide) (by decide)).trans ((keep _ (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans oport)
    have tpW : v.reg (if left then 9 else 8)=rowWord two := by
      cases left <;> exact (sv _ (by decide) (by decide)).trans ((keep _ (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans tport)
    have eq := encode_valid (tip:=tip) (geom.2.1.trans geom.2.2)
    obtain ⟨w,match_,hw,selected,vals,sw⟩ := match_old left v one two opW tpW (hv0 ▸ ow) (hv0 ▸ tw)
      ((sv 5 (by decide) (by decide)).trans nul) (ordinate a b tip) _ eq ⟨nx,ny,den⟩
    have hw0 : w.heap=s.heap := hw.trans hv0
    let prior := choose (ordinate a b tip) one two
    have old (e : RayRow) (m : e∈prior) : e.point=ordinate a b tip ∧ e.Stored w.heap :=
      ⟨(choose_member m).1,hw0 ▸ (choose_member m).2.elim (ow e) (tw e)⟩
    obtain ⟨t,e,register,point,stored,port,reuse,born,frame_,sz,kt⟩ := ensure_row w prior (ordinate a b tip) _ eq old selected
      ((sw 5 (by decide)).trans ((sv 5 (by decide) (by decide)).trans nul)) vals
    have add := Routine.seq_runs 5 (Script.sound _ 5 coords).1 (Routine.seq_runs 5 (Script.sound _ 5 match_).1 register)
    have call := Routine.seq_runs 5 check (Routine.branch_runs (P:=(assign (.clear 37) : Code).code 5) taken add)
    have vs : v.size=s.size := congrArg (fun h => h.keys.card) hv0
    have ws : w.size=s.size := congrArg (fun h => h.keys.card) hw0
    refine ⟨t,some e,call.mono (by simp only [registerCost];omega) (by simp [size,vs,ws]),?_,port,fun x m => Option.some.inj m ▸ stored,
      ?_,?_,fun j m => (frame_ _ (hw0 ▸ m)).trans (congrArg (Finmap.lookup j) hw0),?_,
      (kt _ (by decide)).trans ((sw _ (by decide)).trans ((sv _ (by decide) (by decide)).trans tableU))⟩
    · rw [←tag];simp [directed,tagged,point]
    · intro x mx;obtain rfl := Option.some.inj mx;rw [point];exact fun a m => (reuse a m).1
    · intro x mx;obtain rfl := Option.some.inj mx;rw [point];intro miss;exact (born miss).1.trans (congrArg (fun h : Storage => h.keys.sup Nat.succ) hw0)
    · rw [sz,ws];cases pair : choose (ordinate a b tip) one two <;> simp [prior,point,Option.filter,pair]

end DCH.Merger.Physical.BridgeCode.RayScan

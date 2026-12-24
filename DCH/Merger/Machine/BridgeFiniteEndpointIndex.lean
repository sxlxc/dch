module

public import DCH.Merger.Machine.BridgeFiniteArchiveQueue

/-! Publish or clear the finite-event row in both endpoint rooms.
The program follows the two public locators written by FindBridge.
Every row in a certificate-difference queue takes constant work. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
open PointerMachine FingerTree.Code SourceSplice Capture RayScan
open scoped Classical

structure Entry where
  event : ℕ
  left : ℕ
  right : ℕ
  leftFirst : ℕ
  outgoing : ℕ
  rightFirst : ℕ
  incoming : ℕ

structure Stored (h : Storage) (e : Entry) : Prop where
  ends : Incidence.Written h (e.event,.ptr e.left,.ptr e.right)
  leftFirst : read h e.left 7=some (.ptr e.leftFirst)
  outgoing : read h e.leftFirst 3=some (.ptr e.outgoing)
  rightFirst : read h e.right 7=some (.ptr e.rightFirst)
  incoming : read h e.rightFirst 3=some (.ptr e.incoming)
  liveLeft : e.outgoing∈h.keys
  liveRight : e.incoming∈h.keys

def entry (loc : Point→ℕ) (room : Point→Bool→ℕ) (id : ℕ) (e : Point×Point) : Entry :=
  ⟨id,loc e.1,loc e.2,room e.1 true,room e.1 false,room e.2 true,room e.2 false⟩

theorem stored_of_linked {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {h : Storage} {loc room z id} (seen : z∈I.eventSet)
    (bound : NativePartners.Linked h loc I.left.toFinset I.right.toFinset false id z)
    (rooms : ∀q∈upperVertices I.points,Room h loc room q) :
    Stored h (entry loc room id (RequestQueue.partner I z)) := by
  obtain ⟨a,b,adj,mix,span,words⟩ := bound
  have assigned := RequestQueue.partner_spec ok gp ex seen
  have eq : (a,b)=RequestQueue.partner I z :=
    event_edge_unique upperVertex_x_injective adj assigned.1 z.tag span assigned.2.1
  rw [←eq]
  exact ⟨words,(rooms a adj.1).first,(rooms a adj.1).second,(rooms b adj.2.1).first,(rooms b adj.2.1).second,
    (rooms a adj.1).resident false,(rooms b adj.2.1).resident false⟩

def stamp (insert_ : Bool) : Code :=
  let src : Reg := if insert_ then 36 else 5
  .seq (load 36 2 68) <| .seq (load 36 3 69) <| .seq (load 68 7 68) <|
    .seq (load 68 3 68) <| .seq (load 69 7 69) <| .seq (load 69 3 69) <|
    .seq (putField 68 (incidentField true) src) (putField 69 (incidentField false) src)

def value (insert_ : Bool) (e : Entry) : Word := if insert_ then .ptr e.event else .nil

def paint (insert_ : Bool) (h : Storage) (e : Entry) :=
  setField (setField h e.outgoing (incidentField true) (value insert_ e)) e.incoming (incidentField false) (value insert_ e)

theorem paint_keys (insert_ : Bool) (h : Storage) (e : Entry) :
    (paint insert_ h e).keys=h.keys := by simp only [paint,set_keys]

theorem paint_read (insert_ : Bool) {h : Storage} {e : Entry} (s : Stored h e) (j : ℕ) (f : Fin 9) :
    read (paint insert_ h e) j f =
      if (j=e.outgoing ∧ f=incidentField true) ∨ (j=e.incoming ∧ f=incidentField false) then some (value insert_ e) else read h j f := by
  have rhs : e.incoming∈(setField h e.outgoing (incidentField true) (value insert_ e)).keys := by rw [set_keys];exact s.liveRight
  rw [paint,set_read rhs,set_read s.liveLeft]
  split_ifs <;> tauto

theorem Stored.after_stamp (ins : Bool) {h : Storage} {e x : Entry} (v : Stored h e) (w : Stored h x) :
    Stored (paint ins h e) x := by
  have frame_ (j) (f : Fin 9) (ne : f≠incidentField true) (nf : f≠incidentField false) : read (paint ins h e) j f=read h j f := by simp [paint_read ins v,ne,nf]
  exact ⟨⟨(frame_ _ 2 (by decide) (by decide)).trans w.ends.1,(frame_ _ 3 (by decide) (by decide)).trans w.ends.2⟩,
    (frame_ _ 7 (by decide) (by decide)).trans w.leftFirst,(frame_ _ 3 (by decide) (by decide)).trans w.outgoing,(frame_ _ 7 (by decide) (by decide)).trans w.rightFirst,
    (frame_ _ 3 (by decide) (by decide)).trans w.incoming,by rw [paint_keys];exact w.liveLeft,by rw [paint_keys];exact w.liveRight⟩

theorem stamp_exec (ins : Bool) (s : Mem) (e : Entry) (st : Stored s.heap e)
    (cur : s.reg 36=.ptr e.event) (nul : s.reg 5=.nil) :
    ∃t,(stamp ins).exec s=some t ∧ t.heap=paint ins s.heap e ∧ ∀k : Reg,k∉[68,69] → t.reg k=s.reg k := by
  let a := s.put 68 (.ptr e.left)
  let b := a.put 69 (.ptr e.right)
  let c0 := b.put 68 (.ptr e.leftFirst)
  let c := c0.put 68 (.ptr e.outgoing)
  let d := c.put 69 (.ptr e.rightFirst)
  let m := d.put 69 (.ptr e.incoming)
  let u : Mem := {m with heap:=setField s.heap e.outgoing (incidentField true) (value ins e)}
  let t : Mem := {u with heap:=paint ins s.heap e}
  have al : (load 36 2 68 : Code).exec s=some a := read_exec cur st.ends.1
  have ar : (load 36 3 69 : Code).exec a=some b := read_exec cur st.ends.2
  have rl0 : (load 68 7 68 : Code).exec b=some c0 := read_exec rfl st.leftFirst
  have rl : (load 68 3 68 : Code).exec c0=some c := read_exec rfl st.outgoing
  have rr : (load 69 7 69 : Code).exec c=some d := read_exec rfl st.rightFirst
  have ri : (load 69 3 69 : Code).exec d=some m := read_exec rfl st.incoming
  have src : m.reg (if ins then 36 else 5)=value ins e := by cases ins;exact nul;exact cur
  have hm : m.heap=s.heap := rfl
  have wl : (putField 68 (incidentField true) (if ins then 36 else 5)).exec m=some u := by
    simpa only [src,u,hm] using (putField_exec (s:=m) (b:=68) (v:=if ins then 36 else 5) (f:=incidentField true) (a:=e.outgoing) rfl st.liveLeft)
  have ur : e.incoming∈u.heap.keys := by change e.incoming∈(setField s.heap _ _ _).keys;rw [set_keys];exact st.liveRight
  have src' : u.reg (if ins then 36 else 5)=value ins e := src
  have wr : (putField 69 (incidentField false) (if ins then 36 else 5)).exec u=some t := by
    simpa only [src',t,paint] using (putField_exec (s:=u) (b:=69) (v:=if ins then 36 else 5) (f:=incidentField false) (a:=e.incoming) rfl ur)
  refine ⟨t,by simp only [stamp,Script.exec,al,ar,rl0,rl,rr,ri,wl,wr,Option.bind_some],rfl,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp [t,u,m,d,c,c0,b,a,Store.put,hk]

def advance (ins : Bool) (f : Fin 9) : Code :=
  .seq (stamp ins) (.seq (load 36 f 36) FiniteQueue.mark)

def loop (ins : Bool) (f : Fin 9) : Routine R F :=
  .repeatWhile (.less 19 37) 5 ((advance ins f).code 5)

def program (ins : Bool) (f : Fin 9) : Routine R F := .seq 5 (FiniteQueue.mark.code 5) (loop ins f)
def bit (xs : List Entry) : ℝ := if xs=[] then 0 else 1

private theorem marked (s : Mem) (xs : List Entry) (nil_ : s.reg 5=.nil)
    (cur : s.reg 36=nextAt (xs.map Entry.event) .nil) :
    FiniteQueue.mark.exec s=some (s.put 37 (.scalar (bit xs))) := by
  cases xs <;> simp [FiniteQueue.mark,Script.exec,Comparison.target,cur,nil_,nextAt,bit,set,assign,Atom.exec,Assignment.eval]

theorem walk (ins : Bool) (f : Fin 9) (nl : f≠incidentField true) (nr : f≠incidentField false) (s : Mem) (xs : List Entry)
    (st : ∀e∈xs,Stored s.heap e) (links : Links s.heap f (xs.map Entry.event) .nil)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (ptr : s.reg 36=nextAt (xs.map Entry.event) .nil)
    (flag : s.reg 37=.scalar (bit xs)) :
    ∃t,(loop ins f).Runs s t (((advance ins f).cost+2)*xs.length+1) s.size ∧
      t.heap=xs.foldl (paint ins) s.heap ∧ ∀k : Reg,k∉[36,37,68,69] → t.reg k=s.reg k := by
  induction xs generalizing s with
  | nil =>
    have test : (Comparison.less 19 37).target s=some false := by simp [Comparison.target,zero,flag,bit]
    exact ⟨s,by simpa only [loop,List.length_nil,Nat.mul_zero,Nat.zero_add] using (Routine.while_done (reg:=5) (body:=(advance ins f).code 5) test),rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    have test : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,zero,flag,bit]
    have rep := st e List.mem_cons_self
    obtain ⟨u,act,h,regs⟩ := stamp_exec ins s e rep ptr nil_
    have frame_ (j) : read u.heap j f=read s.heap j f := by simp [h,paint_read ins rep,nl,nr]
    let v := u.put 36 (nextAt (es.map Entry.event) .nil)
    let w := v.put 37 (.scalar (bit es))
    have next : (load 36 f 36 : Code).exec u=some v := read_exec ((regs 36 (by decide)).trans ptr) ((frame_ _).trans links.1)
    have mark_ := marked v es ((regs 5 (by decide)).trans nil_) rfl
    have tick : (advance ins f).exec s=some w := by simp only [advance,Script.exec,act,next,mark_,Option.bind_some,w]
    have same (k : Reg) (hk : k∉[36,37,68,69]) : w.reg k=s.reg k := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      exact (Function.update_of_ne hk.2.1 ..).trans ((Function.update_of_ne hk.1 ..).trans (regs k (by simp [hk])))
    obtain ⟨t,run,end_,hold⟩ := ih w (fun x m => h ▸ rep.after_stamp ins (st x (.tail _ m)))
      (links.2.copy (fun j _ => frame_ j)) ((same 5 (by decide)).trans nil_) ((same 19 (by decide)).trans zero) rfl rfl
    have size : w.size=s.size := congrArg Finset.card ((congrArg Finmap.keys h).trans (paint_keys ..) : w.heap.keys=s.heap.keys)
    refine ⟨t,(Routine.while_step test (Script.sound _ 5 tick).1 run).mono ?_ ?_,end_.trans (congrArg (es.foldl (paint ins)) h),
      fun k hk => (hold k hk).trans (same k hk)⟩
    · rw [List.length_cons,Nat.mul_succ];omega
    · simp [size]

theorem run (ins : Bool) (f : Fin 9) (nl : f≠incidentField true) (nr : f≠incidentField false) (s : Mem) (xs : List Entry)
    (st : ∀e∈xs,Stored s.heap e) (links : Links s.heap f (xs.map Entry.event) .nil)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (ptr : s.reg 36=nextAt (xs.map Entry.event) .nil) :
    ∃t,(program ins f).Runs s t (FiniteQueue.mark.cost+1+(((advance ins f).cost+2)*xs.length+1)) s.size ∧
      t.heap=xs.foldl (paint ins) s.heap ∧ ∀k : Reg,k∉[36,37,68,69] → t.reg k=s.reg k := by
  let m := s.put 37 (.scalar (bit xs))
  have first := marked s xs nil_ ptr
  obtain ⟨t,go,heap,regs⟩ := walk ins f nl nr m xs st links nil_ zero ptr rfl
  refine ⟨t,(Routine.seq_runs 5 (Script.sound _ 5 first).1 go).mono le_rfl (by simp [m,Store.size,Store.put]),heap,?_⟩
  intro k hk
  have ne : k≠37 := fun eq => hk (by simp [eq])
  exact (regs k hk).trans (Function.update_of_ne ne ..)

end DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex

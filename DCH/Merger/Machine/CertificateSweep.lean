module

public import DCH.Merger.Machine.CertificateSweepStep

/-! From two source cursors, generate the reverse-order proposal list of
the linear edge sweep. The last vertex contributes its singleton edge,
as in the geometric overlay definition. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
open PointerMachine FingerTree.Code SourceSplice Publish Overlay
open scoped Classical

def info (p : Proposal) : Edge × Edge := (⟨p.a.point,p.b.point⟩,⟨p.c.point,p.d.point⟩)
def tip (a : Cell) (as : List Cell) := as.head?.getD a
def model (xs : List Cell) := edges (xs.map Cell.point)
theorem model_cons (a : Cell) (as : List Cell) : model (a::as)=⟨a.point,(tip a as).point⟩::model as := by cases as <;> rfl

def SourceEdge (xs : List Cell) (a b : Cell) := ∃ pre tail,xs=pre++a::tail ∧ tip a tail=b

structure SourcePair (xs ys : List Cell) (p : Proposal) : Prop where
  left : SourceEdge xs p.a p.b
  right : SourceEdge ys p.c p.d

theorem SourceEdge.cons {xs a b} (edge : SourceEdge xs a b) (c : Cell) : SourceEdge (c::xs) a b := by
  obtain ⟨pre,tail,rfl,last⟩ := edge
  exact ⟨c::pre,tail,rfl,last⟩

theorem SourceEdge.members {xs a b} (edge : SourceEdge xs a b) : a∈xs ∧ b∈xs := by
  obtain ⟨pre,tail,rfl,rfl⟩ := edge
  have second : tip a tail∈a::tail := by cases tail <;> simp [tip]
  exact ⟨List.mem_append_right _ List.mem_cons_self,List.mem_append_right _ second⟩

theorem SourceEdge.edge {xs a b} (source : SourceEdge xs a b) : (⟨a.point,b.point⟩ : Edge)∈model xs := by
  obtain ⟨pre,tail,rfl,rfl⟩ := source
  induction pre with
  | nil => rw [List.nil_append,model_cons];exact List.mem_cons_self
  | cons c cs ih => rw [List.cons_append,model_cons];exact List.mem_cons_of_mem _ ih

def stepCost := (Script.seq (loadEnd 22 23) (loadEnd 24 25)).cost+1+(1+1+(record.cost+1+(Script.seq advance flag).cost))
abbrev Reserved (k : Reg) := k∉[22,23,24,25,26,28,30,31,37]

private theorem chain_lift {h k : Storage} {ids} (al : Allocated h k ids) {xs : List Cell} (c : Chain h 1 xs) : Chain k 1 xs := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    obtain ⟨row,lk,b,n,⟨pr,r,xx,yy⟩,tail⟩ := c
    exact ⟨row,al.lookup lk,b,n,⟨pr,al.lookup r,xx,yy⟩,ih tail⟩

private theorem link {h : Storage} {a : Cell} {as : List Cell} (c : Chain h 1 (a::as)) :
    read h a.addr 1=some (head as) := by obtain ⟨row,lk,_,next,_,_⟩ := c;simp [FingerTree.Code.read,lk,next]

private theorem tip_mem (a : Cell) (as : List Cell) : tip a as∈a::as := by cases as <;> simp [tip]
private theorem objects {h a as c cs} (l : Chain h 1 (a::as)) (r : Chain h 1 (c::cs)) (i : ℕ) :
    ∀ j,HasPayload h ((⟨i,a,tip a as,c,tip c cs⟩ : Proposal).cells j) := by
  intro j
  fin_cases j <;> first | exact Chain.hasPayload l List.mem_cons_self | exact Chain.hasPayload r List.mem_cons_self
                        | exact Chain.hasPayload l (tip_mem a as) | exact Chain.hasPayload r (tip_mem c cs)

private theorem step_run (s : Mem) (a : Cell) (as : List Cell) (c : Cell) (cs : List Cell)
    (ac : Chain s.heap 1 (a::as)) (bc : Chain s.heap 1 (c::cs))
    (x : s.reg 22=.ptr a.addr) (y : s.reg 24=.ptr c.addr) (nil_ : s.reg 5=.nil) :
    let u := tip a as
    let v := tip c cs
    let p : Proposal := ⟨fresh s,a,u,c,v⟩
    let xs := if lesser u v then as else a::as
    let ys := if lesser u v then c::cs else cs
    ∃ t,step.Runs s t stepCost (s.size+1) ∧ t.heap=s.heap.insert p.row (data p (s.reg 26)) ∧
      p.Stored t.heap ∧ read t.heap p.row 8=some (s.reg 26) ∧ t.reg 26=.ptr p.row ∧
      t.reg 22=head xs ∧ t.reg 24=head ys ∧ t.reg 37=.scalar (armed xs ys) ∧
      ∀ k : Reg,Reserved k → t.reg k=s.reg k := by
  let u := tip a as
  let v := tip c cs
  let p : Proposal := ⟨fresh s,a,u,c,v⟩
  let t1 := s.put 23 (.ptr u.addr)
  let t2 := t1.put 25 (.ptr v.addr)
  have f1 : (loadEnd 22 23).exec s=some t1 := loadEnd_exec 22 23 (by decide) (by decide) ac x nil_
  have f2 : (loadEnd 24 25).exec t1=some t2 := loadEnd_exec (s:=t1) 24 25 (by decide) (by decide) bc y nil_
  have prep : (Script.seq (loadEnd 22 23) (loadEnd 24 25)).exec s=some t2 := by simp [Script.exec,f1,f2]
  let t3 := make t2 p
  have rec_ : record.exec (allocation t2 28)=some t3 := record_exec t2 a u c v x rfl y rfl
  obtain ⟨stored,nxt,al⟩ := recorded t2 p (fresh_unused s) (objects ac bc _)
  have l : read t3.heap a.addr 1=some (head as) := allocated_read al (link ac)
  have r : read t3.heap c.addr 1=some (head cs) := allocated_read al (link bc)
  have au : HasPayload t3.heap u := stored.data 1
  have cv : HasPayload t3.heap v := stored.data 3
  obtain ⟨t4,move,heap,curA,curB,reg⟩ := advance_exec (s:=t3) as cs x (by rfl) y (by rfl) au cv l r
  let xs := if lesser u v then as else a::as
  let ys := if lesser u v then c::cs else cs
  let t := t4.put 37 (.scalar (armed xs ys))
  have test : flag.exec t4=some t := flag_exec t4 xs ys curA curB ((reg 5 (by decide)).trans nil_)
  have checked : (Script.seq advance flag).exec t3=some t := by simp [Script.exec,move,test]
  have start := Routine.seq_runs 5 (Script.sound _ 5 prep).1 (Routine.seq_runs 5 (allocate_runs t2 28)
    (Routine.seq_runs 5 (Script.sound _ 5 rec_).1 (Script.sound _ 5 checked).1))
  have allocated : (allocation t2 28).size=s.size+1 := by change (s.heap.insert (fresh s) (fun _ => .nil)).keys.card=s.size+1;rw [insertKeys,Finset.card_insert_of_notMem (fresh_unused s)];rfl
  have made : t3.size=s.size+1 := al.size
  refine ⟨t,start.mono le_rfl ?_,heap,heap ▸ stored,heap ▸ nxt,(reg 26 (by decide)).trans rfl,curA,curB,rfl,?_⟩
  · change max s.size (max (s.size+1) (max (allocation t2 28).size t3.size))≤s.size+1;simp [allocated,made]
  · intro k safe
    simp only [Reserved,List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    have q := reg k (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto)
    exact (Function.update_of_ne (by tauto : k≠37) ..).trans (q.trans (by simp [t3,make,t2,t1,Store.put,safe]))

structure History (base : Storage) (s : Mem) (ps : List Proposal) : Prop where
  allocated : Allocated base s.heap (ps.map Proposal.row)
  stored : ∀ p∈ps,p.Stored s.heap
  links : Links s.heap 8 (ps.map Proposal.row) .nil
  head_ : s.reg 26=nextAt (ps.map Proposal.row) .nil
  originals : ∀ p∈ps,∀ i,HasPayload base (p.cells i)

theorem History.apart {base s ps} (h : History base s ps) : Apart ps := by
  intro p mem i
  obtain ⟨own,rec,lk,_,_⟩ := h.originals p mem i
  exact ⟨fun bad => separate_nodes h.allocated _ bad (Finmap.mem_of_lookup_eq_some (fetch own).choose_spec.1),
    fun bad => separate_nodes h.allocated _ bad (Finmap.mem_of_lookup_eq_some lk)⟩

private theorem nextHistory {base s acc p t} (h : History base s acc)
    (heap : t.heap=s.heap.insert p.row (data p (s.reg 26))) (fresh : p.row∉s.heap.keys)
    (stored : p.Stored t.heap) (link : read t.heap p.row 8=some (s.reg 26))
    (head_ : t.reg 26=.ptr p.row) (orig : ∀ i,HasPayload base (p.cells i)) : History base t (p::acc) := by
  have al : Allocated s.heap t.heap [p.row] := heap ▸ Allocated.push .nil _ _ fresh
  have all_ : Allocated base t.heap (p.row::acc.map Proposal.row) := heap ▸ Allocated.push h.allocated _ _ fresh
  refine ⟨all_,?_,⟨by rw [link,h.head_],links_lift al h.links⟩,head_,?_⟩
  · intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact stored
    · have z := h.stored q m
      exact ⟨allocated_read al z.a,allocated_read al z.b,allocated_read al z.c,allocated_read al z.d,fun i => payload_lift al (z.data i)⟩
  · intro q m;rcases List.mem_cons.mp m with rfl|m;exact orig;exact h.originals q m

private theorem scan (base : Storage) (xs ys : List Cell) (s : Mem) (acc : List Proposal)
    (history : History base s acc) (ac : Chain base 1 xs) (bc : Chain base 1 ys)
    (x : s.reg 22=head xs) (y : s.reg 24=head ys)
    (armed_ : s.reg 37=.scalar (armed xs ys)) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t ps, loop.Runs s t ((stepCost+2)*(xs.length+ys.length)+1) (s.size+xs.length+ys.length) ∧
      History base t ps ∧ ps.map info=(Overlay.sweep (model xs) (model ys)).reverse++acc.map info ∧
      (∀ p∈ps,p∈acc ∨ SourcePair xs ys p) ∧ ∀ k : Reg,Reserved k → t.reg k=s.reg k := by
  generalize nEq : xs.length+ys.length=n
  induction n using Nat.strong_induction_on generalizing xs ys s acc with
  | h n ih =>
    have stop (empty : xs=[] ∨ ys=[]) : ∃ t ps, loop.Runs s t ((stepCost+2)*n+1) (s.size+xs.length+ys.length) ∧
        History base t ps ∧ ps.map info=(Overlay.sweep (model xs) (model ys)).reverse++acc.map info ∧
        (∀ p∈ps,p∈acc ∨ SourcePair xs ys p) ∧ ∀ k : Reg,Reserved k → t.reg k=s.reg k := by
      have done_ : (Comparison.less 19 37).target s=some false := by rcases empty with rfl|rfl <;> simp [Comparison.target,armed_,zero,armed]
      refine ⟨s,acc,(Routine.while_done (reg:=5) (body:=step) done_).mono (by omega) (by omega),history,?_,fun _ m => .inl m,fun _ _ => rfl⟩
      rcases empty with rfl|rfl
      · simp [model,edges,Overlay.sweep]
      · cases eq : model xs <;> simp [model,edges,Overlay.sweep]
    cases xs with
    | nil => exact stop (.inl rfl)
    | cons a as =>
      cases ys with
      | nil => exact stop (.inr rfl)
      | cons c cs =>
        let u := tip a as
        let v := tip c cs
        let p : Proposal := ⟨fresh s,a,u,c,v⟩
        let ax := if lesser u v then as else a::as
        let cy := if lesser u v then c::cs else cs
        have go : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,armed_,zero,armed]
        obtain ⟨t,one,heap,stored,next,port,x',y',arm,frame⟩ := step_run s a as c cs
          (chain_lift history.allocated ac) (chain_lift history.allocated bc) x y nil_
        have newH : History base t (p::acc) := nextHistory history heap (fresh_unused s) stored next port (objects ac bc _)
        have xx : Chain base 1 ax := by unfold ax;split;exact ac.tail;exact ac
        have yy : Chain base 1 cy := by unfold cy;split;exact bc;exact bc.tail
        have sizeDrop : ax.length+cy.length+1=n := by cases eq : lesser u v <;> simpa [ax,cy,eq,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using nEq
        obtain ⟨z,ps,tail,rep,order,roots,regs⟩ := ih (ax.length+cy.length) (by omega) ax cy t (p::acc) newH xx yy x' y'
          arm ((frame 5 (by decide)).trans nil_) ((frame 19 (by decide)).trans zero) rfl
        have visited : Overlay.sweep (model (a::as)) (model (c::cs))=info p::Overlay.sweep (model ax) (model cy) := by
          rw [model_cons,model_cons,Overlay.sweep]
          by_cases h : u.point.1≤v.point.1 <;> simp [p,u,v,ax,cy,lesser,info,model_cons,h]
        have grew : t.size=s.size+1 := by change t.heap.keys.card=_;rw [heap,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)];rfl
        have combined := Routine.while_step go one tail
        refine ⟨z,ps,combined.mono ?_ ?_,rep,by rw [visited,order];simp,?_,fun k safe => (regs k safe).trans (frame k safe)⟩
        · rw [←sizeDrop];ring_nf;omega
        · simp only [List.length_cons] at nEq ⊢;omega
        · intro q m
          rcases roots q m with prev|pair
          · rcases List.mem_cons.mp prev with rfl|old
            · exact .inr ⟨⟨[],as,rfl,rfl⟩,⟨[],cs,rfl,rfl⟩⟩
            · exact .inl old
          · obtain ⟨l,r⟩ := pair
            cases h : lesser u v
            · exact .inr ⟨by simpa only [ax,h,Bool.false_eq_true,ite_false] using l,
                (show SourceEdge cs q.c q.d by simpa only [cy,h,Bool.false_eq_true,ite_false] using r).cons c⟩
            · exact .inr ⟨(show SourceEdge as q.a q.b by simpa only [ax,h,ite_true] using l).cons a,
                by simpa only [cy,h,ite_true] using r⟩

/-- The proposed edge pairs and their order come from the two source
threads. This routine can run on a local pair of represented chain
slices or on the two full inputs when constructing the archive. -/
theorem run_anchored (xs ys : List Cell) (s : Mem) (ac : Chain s.heap 1 xs) (bc : Chain s.heap 1 ys)
    (x : s.reg 22=head xs) (y : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) :
    ∃ t ps, survey.Runs s t ((stepCost+2)*(xs.length+ys.length)+5) (s.size+xs.length+ys.length) ∧
      History s.heap t ps ∧ ps.map info=(Overlay.sweep (model xs) (model ys)).reverse ∧
      (∀ p∈ps,SourcePair xs ys p) ∧ ∀ k : Reg,Reserved k → t.reg k=s.reg k := by
  let u := s.put 37 (.scalar (armed xs ys))
  have init := flag_exec s xs ys x y nil_
  have initial : History s.heap u [] := ⟨.nil,by simp,trivial,start,by simp⟩
  obtain ⟨t,ps,walk,history,order,ports,keep⟩ := scan s.heap xs ys u [] initial ac bc x y rfl nil_ zero
  have whole := Routine.seq_runs 5 (Script.sound _ 5 init).1 walk
  refine ⟨t,ps,whole.mono ?_ (by change max s.size (s.size+xs.length+ys.length)≤_;omega),history,by simpa using order,by simpa using ports,?_⟩
  · change 3+1+(_+1)≤_+5
    omega
  · intro k h
    exact (keep _ h).trans (Function.update_of_ne (fun eq => h (by simp [eq])) ..)

theorem run (xs ys : List Cell) (s : Mem) (ac : Chain s.heap 1 xs) (bc : Chain s.heap 1 ys)
    (x : s.reg 22=head xs) (y : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) :
    ∃ t ps, survey.Runs s t ((stepCost+2)*(xs.length+ys.length)+5) (s.size+xs.length+ys.length) ∧
      History s.heap t ps ∧ ps.map info=(Overlay.sweep (model xs) (model ys)).reverse ∧
      ∀ k : Reg,Reserved k → t.reg k=s.reg k := by
  obtain ⟨t,ps,call,hist,path,_,regs⟩ := run_anchored xs ys s ac bc x y start nil_ zero
  exact ⟨t,ps,call,hist,path,regs⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep

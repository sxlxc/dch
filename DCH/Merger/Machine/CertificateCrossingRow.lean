module

public import DCH.Merger.Machine.CertificateCrossing

/-! Test a proposed pair of certificate edges by following four
endpoint-shell references. The program writes a positive homogeneous
column exactly when the two open segments cross transversely. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice SharedHandle Set
open scoped Classical

structure Proposal where
  row : ℕ
  a : Cell
  b : Cell
  c : Cell
  d : Cell

def Proposal.cells (p : Proposal) : Fin 6 → Cell := ![p.a,p.b,p.c,p.d,p.a,p.a]
def Proposal.edges (p : Proposal) : EdgePair := geom p.cells

structure Proposal.Stored (p : Proposal) (h : Storage) : Prop where
  a : read h p.row 2=some (.ptr p.a.addr)
  b : read h p.row 3=some (.ptr p.b.addr)
  c : read h p.row 5=some (.ptr p.c.addr)
  d : read h p.row 6=some (.ptr p.d.addr)
  data : ∀ i, HasPayload h (p.cells i)

def inputs : Code := .seq (load 36 2 10) <| .seq (load 36 3 11) <| .seq (load 36 5 12) <|
  .seq (load 36 6 13) <| .seq (assign (.copy 10 14)) <| .seq (assign (.copy 10 15)) (set 4 0)

theorem input_exec (p : Proposal) (s : Mem) (stored : p.Stored s.heap) (head_ : s.reg 36=.ptr p.row) :
    ∃ t,inputs.exec s=some t ∧ t.heap=s.heap ∧ Cursors p.cells 0 t ∧
      ∀ k : Reg, k∉[4,10,11,12,13,14,15] → t.reg k=s.reg k := by
  let s1 := s.put 10 (.ptr p.a.addr)
  let s2 := s1.put 11 (.ptr p.b.addr)
  let s3 := s2.put 12 (.ptr p.c.addr)
  let s4 := s3.put 13 (.ptr p.d.addr)
  let t := ((s4.put 14 (.ptr p.a.addr)).put 15 (.ptr p.a.addr)).put 4 (.scalar 0)
  have r1 : (load 36 2 10 : Code).exec s=some s1 := read_exec head_ stored.a
  have r2 : (load 36 3 11 : Code).exec s1=some s2 := read_exec (s:=s1) head_ stored.b
  have r3 : (load 36 5 12 : Code).exec s2=some s3 := read_exec (s:=s2) head_ stored.c
  have r4 : (load 36 6 13 : Code).exec s3=some s4 := read_exec (s:=s3) head_ stored.d
  refine ⟨t,by unfold inputs;rw [Script.exec,r1,Option.bind_some,Script.exec,r2,Option.bind_some,
    Script.exec,r3,Option.bind_some,Script.exec,r4,Option.bind_some];rfl,rfl,⟨by norm_num [t,Store.put],?_⟩,?_⟩
  · intro i;fin_cases i <;> rfl
  · intro k ne
    simp only [List.mem_cons,not_or] at ne
    simp [t,s4,s3,s2,s1,Store.put,ne]

abbrev Bound := Fin 13 × Bool

def testBounds : List Bound → Code
  | [] => assign (.copy 36 18)
  | (i,low)::rest =>
    .seq (assign (.arithmetic .mul (valueReg i) 31 32)) <|
      .branch (if low then .less 32 30 else .less 30 32) (testBounds rest) (assign (.clear 18))

def bounds : List Bound := [(0,true),(2,false),(4,true),(6,false)]

def acceptsBound (v : Fin 13→ℝ) (n d : ℝ) (b : Bound) : Prop :=
  if b.2 then v b.1*d<n else n<v b.1*d

private theorem test_bounds (ks : List Bound) (s : Mem) (v : Fin 13→ℝ) (typed : Typed s v) (n d : ℝ)
    (num : s.reg 30=.scalar n) (den : s.reg 31=.scalar d) :
    ∃ t,(testBounds ks).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if ∀ k∈ks, acceptsBound v n d k then s.reg 36 else .nil) ∧
      ∀ k : Reg, k≠18 → k≠32 → t.reg k=s.reg k := by
  induction ks generalizing s with
  | nil => exact ⟨s.put 18 (s.reg 36),rfl,rfl,by simp [Store.put],fun k ne _ => Function.update_of_ne ne ..⟩
  | cons k ks ih =>
    obtain ⟨i,low⟩ := k
    let u := s.put 32 (.scalar (v i*d))
    have first : (assign (.arithmetic .mul (valueReg i) 31 32) : Code).exec s=some u := by
      simp [assign,Script.exec,Atom.exec,Assignment.eval,typed i,den,Arithmetic.eval,u]
    have flag : (if low then Comparison.less 32 30 else .less 30 32).target u=some (decide (acceptsBound v n d (i,low))) := by
      cases low <;> simp [Comparison.target,acceptsBound,u,Store.put,num]
    have typed' : Typed u v := fun i => (Function.update_of_ne (by intro eq;have h := congrArg Fin.val eq;change 40+i.val=32 at h;omega) ..).trans (typed i)
    by_cases yes : acceptsBound v n d (i,low)
    · obtain ⟨t,last,heap,answer,regs⟩ := ih u typed' num den
      exact ⟨t,by simp [testBounds,Script.exec,first,flag,yes,last],heap,by simpa [yes,List.forall_mem_cons,u,Store.put] using answer,
        fun k h ne => (regs k h ne).trans (Function.update_of_ne ne ..)⟩
    · exact ⟨u.put 18 .nil,by simp only [testBounds,Script.exec,first,Option.bind_some,flag,decide_eq_false yes,Bool.false_eq_true,ite_false];rfl,rfl,
        by simp [yes,Store.put],fun k h ne => (Function.update_of_ne h ..).trans (Function.update_of_ne ne ..)⟩

def detect : Code := .seq inputs <| .seq sample <| .seq arithmetic (testBounds bounds)

theorem detect_exec (p : Proposal) (s : Mem) (stored : p.Stored s.heap) (head_ : s.reg 36=.ptr p.row) :
    ∃ t, detect.exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if ∃ x,p.edges.Meets x then .ptr p.row else .nil) ∧
      t.reg 30=.scalar p.edges.num ∧ t.reg 31=.scalar p.edges.denom ∧
      ∀ k : Reg, k.val<40 → k∉[4,10,11,12,13,14,15,18,30,31,32] → t.reg k=s.reg k := by
  obtain ⟨a,get,ah,cursors,ak⟩ := input_exec p s stored head_
  obtain ⟨b,read_,bh,bk,typed⟩ := sample_all p.cells 0 a (ah ▸ stored.data) cursors
  obtain ⟨c,computed,ch,ct,n,d,ck⟩ := arithmetic_exec typed
  obtain ⟨t,tests,th,answer,tk⟩ := test_bounds bounds c _ ct _ _ n d
  have correct : (∀ k∈bounds, acceptsBound (sampleVal p.cells 0) p.edges.num p.edges.denom k) ↔ p.edges.accepts := by
    simp only [bounds,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    rfl
  have h36 := (ck 36 (by decide) (by decide) (by decide)).trans ((bk 36 (by decide)).trans ((ak 36 (by decide)).trans head_))
  simp only [show (∀ k∈bounds, acceptsBound (sampleVal p.cells 0) (geom p.cells).num (geom p.cells).denom k) ↔ ∃ x,p.edges.Meets x from correct.trans p.edges.accepts_iff,h36] at answer
  refine ⟨t,by simp [detect,Script.exec,get,read_,computed,tests],th.trans (ch.trans (bh.trans ah)),answer,
    (tk 30 (by decide) (by decide)).trans n,(tk 31 (by decide) (by decide)).trans d,?_⟩
  intro k low safe
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  exact (tk k (by tauto) (by tauto)).trans ((ck k low (by tauto) (by tauto)).trans
    ((bk k low).trans (ak k (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
      (show k≠4 ∧ k≠10 ∧ k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠14 ∧ k≠15 from by tauto)))))

def writeColumn : Code := .seq (putField 36 0 30) (putField 36 7 31)
def materialize : Code := .seq detect (.branch (.equal 18 5) .skip writeColumn)

/-- The native call finds or rejects the crossing from four source
pointers. Only a successful match writes the numerator and denominator.
It preserves the source proposals, links and partner fields. -/
theorem materialize_exec (p : Proposal) (s : Mem) (stored : p.Stored s.heap) (head_ : s.reg 36=.ptr p.row) (nil_ : s.reg 5=.nil) :
    ∃ t,materialize.exec s=some t ∧ t.heap.keys=s.heap.keys ∧
      t.reg 18=(if ∃ x,p.edges.Meets x then .ptr p.row else .nil) ∧
      (∀ x,p.edges.Meets x → Column t.heap (p.row,x)) ∧
      (∀ a f, a≠p.row ∨ (f≠0 ∧ f≠7) → read t.heap a f=read s.heap a f) ∧
      (∀ k : Reg, k.val<40 → k∉[4,10,11,12,13,14,15,18,30,31,32] → t.reg k=s.reg k) ∧
      (¬(∃ x,p.edges.Meets x) → t.heap=s.heap) := by
  obtain ⟨u,run,heap,answer,num,den,keep⟩ := detect_exec p s stored head_
  have nul := (keep 5 (by decide) (by decide)).trans nil_
  have cursor := (keep 36 (by decide) (by decide)).trans head_
  by_cases yes : ∃ x,p.edges.Meets x
  · have live : p.row∈u.heap.keys := heap ▸ Finmap.mem_of_lookup_eq_some (fetch stored.a).choose_spec.1
    let v : Mem := {u with heap:=setField u.heap p.row 0 (u.reg 30)}
    let t : Mem := {v with heap:=setField v.heap p.row 7 (v.reg 31)}
    have wr : (putField 36 0 30).exec u=some v := putField_exec cursor live
    have vkeys : v.heap.keys=u.heap.keys := set_keys ..
    have liveV := vkeys ▸ live
    have wr' : (putField 36 7 31).exec v=some t := putField_exec cursor liveV
    refine ⟨t,by simp [materialize,Script.exec,run,Comparison.target,answer,yes,nul,writeColumn,wr,wr'],
      (set_keys ..).trans (vkeys.trans (congrArg _ heap)),answer,?_,?_,keep,fun no => (no yes).elim⟩
    · intro x meet
      obtain ⟨pos,eq⟩ := p.edges.homogeneous meet
      refine ⟨_,pos,?_,?_⟩
      · change read (setField v.heap p.row 7 (v.reg 31)) p.row 0=_
        rw [read_set_other _ _ _ _ _ _ (.inr (by decide)),show v.heap=setField u.heap p.row 0 (u.reg 30) from rfl]
        simp [set_read live,num,eq]
      · change read (setField v.heap p.row 7 (v.reg 31)) p.row 7=_
        simp [set_read liveV,v,den]
    · intro b f away
      rw [show t.heap=setField v.heap p.row 7 (v.reg 31) from rfl,
        read_set_other _ _ _ _ _ _ (away.imp_right And.right),show v.heap=setField u.heap p.row 0 (u.reg 30) from rfl,
        read_set_other _ _ _ _ _ _ (away.imp_right And.left),heap]
  · exact ⟨u,by simp [materialize,Script.exec,run,Comparison.target,answer,yes,nul],congrArg _ heap,answer,
      fun x m => (yes ⟨x,m⟩).elim,fun _ _ _ => heap ▸ rfl,keep,fun _ => heap⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference

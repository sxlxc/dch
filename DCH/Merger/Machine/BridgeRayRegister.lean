module

public import DCH.Merger.Machine.BridgeRayIdentity

/-! Allocate exactly the newly born ray equalities. A retained equality
keeps its identity and its partner fields until its bridge is repaired. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def matchOld (left : Bool) : Code := .seq (assign (.clear 37)) <|
  .seq (testCandidate (if left then 7 else 6)) (testCandidate (if left then 9 else 8))

def choose (p : Point) (a b : Option RayRow) := (candidate p b).or (candidate p a)

theorem match_old (left : Bool) (s : Mem) (a b : Option RayRow)
    (first_ : s.reg (if left then 7 else 6)=rowWord a) (second : s.reg (if left then 9 else 8)=rowWord b)
    (av : ∀e∈a,e.Stored s.heap) (bv : ∀e∈b,e.Stored s.heap)
    (nil_ : s.reg 5=.nil) (p : Point) (v : Homogeneous) (at_ : v.At p) (cur : valuesAt s v) :
    ∃t,(matchOld left).exec s=some t ∧ t.heap=s.heap ∧ t.reg 37=rowWord (choose p a b) ∧ valuesAt t v ∧
      ∀k : Reg,k∉[10,11,12,13,14,37] → t.reg k=s.reg k := by
  let u := s.put 37 .nil
  obtain ⟨w,one,hw,id1,fw⟩ := test_candidate u (if left then 7 else 6) a av (by cases left <;> exact first_)
    (by cases left <;> decide) nil_ p v at_ cur
  have curW : valuesAt w v := ⟨(fw _ (by decide)).trans cur.1,(fw _ (by decide)).trans cur.2.1,(fw _ (by decide)).trans cur.2.2⟩
  have bPort : w.reg (if left then 9 else 8)=rowWord b :=
    (fw _ (by cases left <;> decide)).trans (by cases left <;> exact second)
  obtain ⟨t,two,ht,id2,ft⟩ := test_candidate w (if left then 9 else 8) b (hw ▸ bv) bPort (by cases left <;> decide)
    ((fw 5 (by decide)).trans nil_) p v at_ curW
  refine ⟨t,by simp only [matchOld,Script.exec,show (assign (.clear 37) : Code).exec s=some u from rfl,
    Option.bind_some,one,two],ht.trans hw,?_,⟨(ft _ (by decide)).trans curW.1,(ft _ (by decide)).trans curW.2.1,(ft _ (by decide)).trans curW.2.2⟩,?_⟩
  · have portA : u.reg (if left then 7 else 6)=rowWord a := by cases left <;> exact first_
    rw [id2,bPort,id1,portA]
    cases a <;> cases b <;> simp [candidate,choose,rowWord,u,Store.put,Option.or,Option.filter] <;> split_ifs <;> simp_all
  · intro k h;exact (ft k h).trans ((fw k h).trans (Function.update_of_ne (by simp_all : k≠37) ..))

def stamp : Code := .seq (putField 37 0 30) <| .seq (putField 37 1 31) (putField 37 7 32)
def stampHeap (h : Storage) (i : ℕ) (v : Homogeneous) := setField (setField (setField h i 0 (.scalar v.x)) i 1 (.scalar v.y)) i 7 (.scalar v.d)
def ensure : Routine R F := .branch (.equal 37 5) (.seq 5 (allocate 37) (stamp.code 5)) (.skip R F)
def ensureCost := stamp.cost+3

theorem ensure_row (s : Mem) (prior : Option RayRow) (p : Point) (v : Homogeneous) (at_ : v.At p)
    (match_ : ∀e∈prior,e.point=p ∧ e.Stored s.heap) (id_ : s.reg 37=rowWord prior) (nil_ : s.reg 5=.nil) (cur : valuesAt s v) :
    ∃t e,ensure.Runs s t ensureCost (s.size+1) ∧ e.point=p ∧ e.Stored t.heap ∧ t.reg 37=.ptr e.addr ∧
      (∀r∈prior,e=r ∧ t.heap=s.heap) ∧
      (prior=none → e.addr=fresh s ∧ t.heap=stampHeap (s.heap.insert e.addr (fun _ => .nil)) e.addr v) ∧
      (∀j∈s.heap.keys,t.heap.lookup j=s.heap.lookup j) ∧ t.size=s.size+prior.isNone.toNat ∧
      ∀k : Reg,k≠37 → t.reg k=s.reg k := by
  cases prior with
  | some r =>
    have stop : (Comparison.equal 37 5).target s=some false := by simp [Comparison.target,id_,rowWord,nil_]
    have rr := match_ r rfl
    exact ⟨s,r,(Routine.branch_runs (P:=Routine.seq 5 (allocate 37) (stamp.code 5)) stop (Routine.skip_runs s)).mono
      (by simp [ensureCost]) (by omega),rr.1,rr.2,id_,fun e m => ⟨Option.some.inj m,rfl⟩,by simp,by simp,by simp,fun _ _ => rfl⟩
  | none =>
    let newId := fresh s
    let e : RayRow := ⟨newId,p⟩
    have go : (Comparison.equal 37 5).target s=some true := by simp [Comparison.target,id_,rowWord,nil_]
    let u := allocation s 37
    let a : Mem := {u with heap:=setField u.heap newId 0 (.scalar v.x)}
    let b : Mem := {u with heap:=setField a.heap newId 1 (.scalar v.y)}
    let t : Mem := {u with heap:=setField b.heap newId 7 (.scalar v.d)}
    have owner : u.reg 37=.ptr newId := by simp [u,allocation,newId]
    have live : newId∈u.heap.keys := by simp [u,allocation,newId,insertKeys]
    have alive : newId∈a.heap.keys := by simpa only [a,set_keys] using live
    have blive : newId∈b.heap.keys := by simpa only [b,set_keys] using alive
    have one : (putField 37 0 30 : Code).exec u=some a := by simpa [a,u,allocation,cur.1] using putField_exec (f:=0) (v:=30) owner live
    have two : (putField 37 1 31 : Code).exec a=some b := by simpa [b,a,u,allocation,cur.2.1] using putField_exec (s:=a) (f:=1) (v:=31) owner alive
    have seven : (putField 37 7 32 : Code).exec b=some t := by simpa [t,b,a,u,allocation,cur.2.2] using putField_exec (s:=b) (f:=7) (v:=32) owner blive
    have wrote : stamp.exec u=some t := by simp [stamp,Script.exec,one,two,seven]
    have call := Routine.branch_runs (Q:=Routine.skip R F) go (Routine.seq_runs 5 (allocate_runs s 37) (Script.sound _ 5 wrote).1)
    have sz : u.size=s.size+1 := by simp [u,allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
    have keys : t.heap.keys=u.heap.keys := by simp [t,b,a,set_keys]
    refine ⟨t,e,call.mono (by simp [ensureCost];omega) (by simp [sz]),rfl,⟨v,at_,?_,?_,?_⟩,owner,by simp,fun _ => ⟨rfl,rfl⟩,?_,?_,fun k ne => Function.update_of_ne ne ..⟩
    · change read (setField b.heap newId 7 _) newId 0=_;rw [set_read blive];simp only [and_false,ite_false,show (0:Fin 9)≠7 by decide]
      change read (setField a.heap newId 1 _) newId 0=_;rw [set_read alive];simp only [and_false,ite_false,show (0:Fin 9)≠1 by decide]
      simp [a,set_read live]
    · change read (setField b.heap newId 7 _) newId 1=_;rw [set_read blive];simp only [and_false,ite_false,show (1:Fin 9)≠7 by decide]
      simp [b,set_read alive]
    · simp [t,e,set_read blive]
    · intro j m
      have ne : j≠newId := fun eq => fresh_unused s ((congrArg (fun v => v∈s.heap.keys) eq).mp m)
      simp [t,b,a,u,allocation,newId,setField,Finmap.lookup_insert_of_ne _ ne]
    · change t.heap.keys.card=s.size+1;rw [keys];exact sz

end DCH.Merger.Physical.BridgeCode.RayScan

module

public import DCH.Merger.Machine.BridgeRayTableCall

/-! Decide ray requests from physical equality identities and the two
old endpoint fields. A present row absent from the old ray table is a
birth. A retained row is scheduled exactly when its old bridge uses the
pivot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

theorem issued_iff {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I)
    (left : Bool) (e : RayRow) : directed left e∈I.eventSet ↔ ∃g,issued I g left=some (directed left e) := by
  let z := directed left e
  constructor
  · intro m
    rcases ((eventSet_spec ok gp dis).1 z).mp m with ⟨hf,_,_⟩|⟨dir,tag,shape⟩
    · cases left <;> contradiction
    have same : dir=left := by cases dir <;> cases left <;> simp_all [z,directed]
    subst dir
    exact shape.elim (fun a => ⟨false,sideHit_spec.mpr ⟨rfl,a⟩⟩) (fun b => ⟨true,sideHit_spec.mpr ⟨rfl,b⟩⟩)
  · rintro ⟨g,h⟩
    apply ((eventSet_spec ok gp dis).1 z).mpr
    obtain ⟨tag,shape⟩ := sideHit_spec.mp h
    apply Or.inr
    refine ⟨left,tag,?_⟩
    cases g;exact Or.inl shape;exact Or.inr shape

theorem choose_exists {a b : Option RayRow} {p} : (choose p a b).isSome ↔ (∃e∈a,e.point=p) ∨ (∃e∈b,e.point=p) := by
  cases a <;> cases b <;> simp [choose,candidate,Option.filter,Option.or] <;> split_ifs <;> simp_all

theorem choose_old {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I) (rows : Ray→Option RayRow)
    (valid : Correct I rows) (left : Bool) (e : RayRow) :
    (choose e.point (rows (false,left)) (rows (true,left))).isSome ↔ directed left e∈I.eventSet := by
  rw [choose_exists,issued_iff ok gp dis]
  have source (g : Bool) : (∃a∈rows (g,left),a.point=e.point) ↔ issued I g left=some (directed left e) := by
    rw [←valid (g,left)]
    cases h : rows (g,left) <;> simp [directed]
  constructor
  · intro h;exact h.elim (fun m => ⟨false,(source _).mp m⟩) (fun m => ⟨true,(source _).mp m⟩)
  · rintro ⟨g,m⟩;cases g;exact .inl ((source _).mpr m);exact .inr ((source _).mpr m)

def oldIncidence : Code := .seq (load 37 2 30) <| .seq (load 37 3 31) <|
  .branch (.equal 30 0) (assign (.copy 37 18)) <| .branch (.equal 31 0) (assign (.copy 37 18)) (assign (.clear 18))
def rayRequest (i : Ray) : Code := .seq (load 38 (addressField i) 37) <| .branch (.equal 37 5) (assign (.clear 18)) <|
  .branch (.equal 37 (backup (false,i.2))) oldIncidence <| .branch (.equal 37 (backup (true,i.2))) oldIncidence (assign (.copy 37 18))

theorem incidence_exec (s : Mem) (I : Inputs) (left : Bool) (e : RayRow) (loc : Point→ℕ) (p : Point)
    (ptr : s.reg 37=.ptr e.addr) (at_ : s.reg 0=.ptr (loc p)) (unique : ∀q∈I.visible,loc q=loc p → q=p)
    (bound : NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset left e.addr (directed left e)) :
    ∃t,oldIncidence.exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if ∃b,Assigned I (directed left e) b ∧ (b.1=p ∨ b.2=p) then .ptr e.addr else .nil) ∧
      ∀k : Reg,k∉[18,30,31] → t.reg k=s.reg k := by
  obtain ⟨l,r,edge,mixed,span,pair⟩ := bound
  have ass : Assigned I (directed left e) (l,r) := ⟨edge,span,mixed⟩
  have criterion : (∃b,Assigned I (directed left e) b ∧ (b.1=p ∨ b.2=p)) ↔ loc l=loc p ∨ loc r=loc p := by
    constructor
    · rintro ⟨b,owner,hit⟩
      have eq : b=(l,r) := event_edge_unique upperVertex_x_injective owner.1 edge _ owner.2.1 span
      subst b;exact hit.imp (congrArg loc) (congrArg loc)
    · intro h;exact ⟨_,ass,h.imp (unique _ (mem_upperChain.mpr edge.1)) (unique _ (mem_upperChain.mpr edge.2.1))⟩
  let a := if left then r else l
  let b := if left then l else r
  let m := s.put 30 (.ptr (loc a))
  let n := m.put 31 (.ptr (loc b))
  have pa : read s.heap e.addr 2=some (.ptr (loc a)) := by cases left <;> exact pair.1
  have pb : read s.heap e.addr 3=some (.ptr (loc b)) := by cases left <;> exact pair.2
  have x : (load 37 2 30 : Code).exec s=some m := read_exec ptr pa
  have y : (load 37 3 31 : Code).exec m=some n := read_exec (s:=m) ptr pb
  have flag : (loc l=loc p ∨ loc r=loc p) ↔ loc a=loc p ∨ loc b=loc p := by cases left <;> simp [a,b,or_comm]
  have yes (h : loc a=loc p ∨ loc b=loc p) : (if loc a=loc p then (assign (.copy 37 18) : Code).exec n else
      if loc b=loc p then (assign (.copy 37 18) : Code).exec n else (assign (.clear 18) : Code).exec n)=some (n.put 18 (.ptr e.addr)) := by
    by_cases h₁ : loc a=loc p <;> simp_all [assign,Script.exec,Atom.exec,Assignment.eval,n,m,Store.put]
  have selectA : (Comparison.equal 30 0).target n=some (decide (loc a=loc p)) := by simp [Comparison.target,n,m,Store.put,at_]
  have selectB : (Comparison.equal 31 0).target n=some (decide (loc b=loc p)) := by simp [Comparison.target,n,m,Store.put,at_]
  rw [criterion,flag]
  refine ⟨n.put 18 (if loc a=loc p ∨ loc b=loc p then .ptr e.addr else .nil),?_,rfl,by simp [Store.put],?_⟩
  · simp only [oldIncidence,Script.exec,x,y,Option.bind_some,selectA,selectB,decide_eq_true_eq]
    by_cases h : loc a=loc p ∨ loc b=loc p
    · simp only [h,ite_true];exact yes h
    · simp_all [assign,Script.exec,Atom.exec,Assignment.eval]
  · intro k h;simp only [List.mem_cons,not_or] at h;simp [n,m,Store.put,h]

theorem request_exec (s : Mem) (I J : Inputs) (p : Point) (i : Ray) (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (legalJ : J.Legal) (gpJ : GeneralPosition J.points) (exJ : exclusive J) (dir : ℕ) (loc : Point→ℕ)
    (old now : Ray→Option RayRow) (earlier : Correct I old) (current : Correct J now) (table : Table s.heap dir now)
    (saved : Backup s old) (ad : s.reg 38=.ptr dir) (nil_ : s.reg 5=.nil) (pivot : s.reg 0=.ptr (loc p))
    (inj : ∀q∈I.visible,loc q=loc p → q=p)
    (retained : ∀e∈now i,∀k∈choose e.point (old (false,i.2)) (old (true,i.2)),e=k)
    (fresh_ : ∀e∈now i,choose e.point (old (false,i.2)) (old (true,i.2))=none → ∀g,∀k∈old (g,i.2),e.addr≠k.addr)
    (partners : ∀e∈now i,directed i.2 e∈I.eventSet → NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e)) :
    ∃t,(rayRequest i).exec s=some t ∧ t.heap=s.heap ∧ t.reg 37=rowWord (now i) ∧
      t.reg 18=rowWord ((now i).filter (fun e => directed i.2 e∈requests I J p)) ∧
      ∀k : Reg,k∉[18,30,31,37] → t.reg k=s.reg k := by
  let u := s.put 37 (rowWord (now i))
  have get : (load 38 (addressField i) 37 : Code).exec s=some u := read_exec ad (table i)
  have slotA : u.reg (backup (false,i.2))=rowWord (old (false,i.2)) := (Function.update_of_ne (by cases i with | mk g f => cases g <;> cases f <;> decide : backup (false,i.2)≠37) ..).trans (saved _)
  have slotB : u.reg (backup (true,i.2))=rowWord (old (true,i.2)) := (Function.update_of_ne (by cases i with | mk g f => cases g <;> cases f <;> decide : backup (true,i.2)≠37) ..).trans (saved _)
  have nilU : u.reg 5=.nil := nil_
  have frameU (k : Reg) (ne : k≠37) : u.reg k=s.reg k := Function.update_of_ne ne ..
  cases h : now i with
  | none =>
    have done_ : (Comparison.equal 37 5).target u=some true := by simp [Comparison.target,u,Store.put,h,rowWord,nil_]
    exact ⟨u.put 18 .nil,by simp only [rayRequest,Script.exec,get,Option.bind_some,done_];rfl,rfl,by simp [u,h,Store.put],rfl,
      fun k far => (Function.update_of_ne (by simp_all : k≠18) ..).trans (frameU k (by simp_all))⟩
  | some e =>
    let z := directed i.2 e
    have ptr : u.reg 37=.ptr e.addr := by simp [u,Store.put,h,rowWord]
    have present : (Comparison.equal 37 5).target u=some false := by simp [Comparison.target,ptr,nilU]
    have vi : z∈J.eventSet := (issued_iff legalJ gpJ exJ i.2 e).mpr ⟨i.1,(current i).symm.trans (by simp [h])⟩
    have shape := choose_old ok gp ex old earlier i.2 e
    by_cases was : z∈I.eventSet
    · obtain ⟨v,got⟩ := Option.isSome_iff_exists.mp (shape.mpr was)
      have eq := retained e h v got
      have belongs := (choose_member got).2
      subst v
      have cmp : u.reg (backup (false,i.2))=.ptr e.addr ∨ u.reg (backup (true,i.2))=.ptr e.addr := by
        rcases belongs with m|m
        · exact .inl (slotA.trans (by rw [m];rfl))
        · exact .inr (slotB.trans (by rw [m];rfl))
      obtain ⟨t,test,ht,flag,keep⟩ := incidence_exec u I i.2 e loc p ptr pivot inj (partners e h was)
      have run : (rayRequest i).exec s=some t := by
        simp only [rayRequest,Script.exec,get,Option.bind_some,present,Bool.false_eq_true,ite_false]
        by_cases matchA : u.reg (backup (false,i.2))=.ptr e.addr
        · simp [Comparison.target,ptr,matchA,test]
        · have matchB := cmp.resolve_left matchA
          simp [Comparison.target,ptr,Ne.symm matchA,matchB,test]
      refine ⟨t,run,ht,(keep _ (by decide)).trans ptr,?_,fun k far => (keep _ (by simp_all)).trans (frameU _ (by simp_all))⟩
      simp only [flag,Option.filter_some,rowWord,requests,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_inter]
      change _=(Option.map (fun r => Word.ptr r.addr)
        (if decide ((z∈J.eventSet ∧ z∉I.eventSet) ∨ ((z∈I.eventSet ∧ z∈J.eventSet) ∧ ∃b,Assigned I z b ∧ (b.1=p ∨ b.2=p))) then some e else none)).getD .nil
      simp only [vi,was,true_and,not_true_eq_false,false_or,decide_eq_true_eq]
      split <;> rfl
    · have miss : choose e.point (old (false,i.2)) (old (true,i.2))=none := Option.not_isSome_iff_eq_none.mp (fun m => was (shape.mp m))
      have no (g) : rowWord (old (g,i.2))≠.ptr e.addr := by
        cases hg : old (g,i.2) with
        | none => simp [rowWord]
        | some k => simp [rowWord,Ne.symm (fresh_ e h miss g k hg)]
      have request : z∈requests I J p := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨vi,was⟩)
      let t := u.put 18 (.ptr e.addr)
      have run : (rayRequest i).exec s=some t := by
        simp only [rayRequest,Script.exec,get,Option.bind_some,present,Bool.false_eq_true,ite_false]
        simp [Comparison.target,ptr,slotA,slotB,Ne.symm (no false),Ne.symm (no true),assign,Script.exec,Atom.exec,Assignment.eval,t]
      refine ⟨t,run,rfl,ptr,?_,fun k far => (Function.update_of_ne (by simp_all : k≠18) ..).trans (frameU _ (by simp_all))⟩
      simp [t,Store.put,Option.filter,rowWord,show directed i.2 e∈requests I J p from request]

end DCH.Merger.Physical.BridgeCode.RayScan

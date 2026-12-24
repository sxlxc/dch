module

public import DCH.Merger.Machine.CertificateColumnsHeap

/-! Compare two local streams of equality rows. The ordinary next links
and both partner fields remain intact. Unmatched rows of the first stream
are threaded through scratch field four. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice RequestQueue
open scoped Classical

inductive Step | emit | match_ | advance

def action (x : Row) : List Row → Step
  | [] => .emit
  | y::_ => if x.2<y.2 then .emit else if y.2<x.2 then .advance else .match_

def signal (x : Row) : Step → Word
  | .emit => .ptr x.1 | .match_ => .nil | .advance => .scalar 0

def choose : Code := .branch (.equal 38 5) (assign (.copy 36 18))
  (.seq (compare 38) (.branch (.less 30 31) (assign (.copy 36 18))
    (.branch (.less 31 30) (set 18 0) (assign (.clear 18)))))
def repeated (x : Row) : List Row → Bool
  | [] => false | y::_ => decide (x.2=y.2)

def selected (x : Row) (xs ys : List Row) : Step := if repeated x xs then .match_ else action x ys

/-- Consecutive bands can share their boundary. Keep only its last
occurrence, so neither side emits duplicate columns. -/
def uniqueRows : List Row → List Row
  | [] => []
  | x::xs => if repeated x xs then uniqueRows xs else x::uniqueRows xs

def classify : Code := .seq (load 36 1 31) (.branch (.equal 31 5) choose
  (.seq (compare 31) (.branch (.equal 30 31) (assign (.clear 18)) choose)))
def tick : Code := .seq classify (.branch (.equal 18 19) (load 38 1 38) nextRow)
def loop : Routine R F := .repeatWhile (.less 19 37) 5 (tick.code 5)
def program : Routine R F := .seq 5 (testCursor.code 5) loop

private theorem choose_exec {s : Mem} (x : Row) (ys : List Row) (xp : s.reg 36=.ptr x.1)
    (key : Column s.heap x) (yp : s.reg 38=Incidence.head ys)
    (domain : Stream s.heap ys) (null : s.reg 5=.nil) :
    ∃ t, choose.exec s=some t ∧ t.heap=s.heap ∧ t.reg 18=signal x (action x ys) ∧
      ∀ k : Reg, k≠18 → k≠30 → k≠31 → t.reg k=s.reg k := by
  cases ys with
  | nil =>
    refine ⟨s.put 18 (.ptr x.1),?_,rfl,rfl,fun k h _ _ => Function.update_of_ne h ..⟩
    simp [choose,Script.exec,Comparison.target,yp,null,Incidence.head,assign,Atom.exec,Assignment.eval,xp]
  | cons y ys =>
    obtain ⟨u,d,run,heap,pos,a,b,save⟩ := compare_exec 38 (by decide) (by decide) key domain.1 xp yp
    have same := (save 36 (by decide) (by decide) (by decide)).trans xp
    refine ⟨u.put 18 (signal x (action x (y::ys))),?_,heap,rfl,fun k h i j => (Function.update_of_ne h ..).trans (save k h i j)⟩
    by_cases lt : x.2<y.2 <;> by_cases gt : y.2<x.2 <;>
      simp [choose,Script.exec,Comparison.target,null,yp,Incidence.head,run,a,b,same,
        mul_lt_mul_iff_left₀ pos,signal,action,assign,Atom.exec,Assignment.eval,set,lt,gt]

private theorem classify_exec {s : Mem} (x : Row) (xs ys : List Row) (xp : s.reg 36=.ptr x.1)
    (src : Stream s.heap (x::xs)) (yp : s.reg 38=Incidence.head ys)
    (domain : Stream s.heap ys) (null : s.reg 5=.nil) :
    ∃ t, classify.exec s=some t ∧ t.heap=s.heap ∧ t.reg 18=signal x (selected x xs ys) ∧
      ∀ k : Reg, k≠18 → k≠30 → k≠31 → t.reg k=s.reg k := by
  let u := s.put 31 (Incidence.head xs)
  have start : (load 36 1 31 : Code).exec s=some u := read_exec xp src.2.1
  unfold classify
  rw [Script.exec,start,Option.bind_some]
  cases xs with
  | nil =>
    obtain ⟨t,done_,heap,val,regs⟩ := choose_exec (s:=u) x ys xp src.1 yp domain null
    refine ⟨t,?_,heap,by simpa [selected,repeated] using val,fun k a b c => (regs k a b c).trans (Function.update_of_ne c ..)⟩
    simp only [Script.exec,Comparison.target,u,Store.put,Function.update_self,Function.update_of_ne (by decide : (5:Reg)≠31),
      Incidence.head,null,decide_true,Option.bind_some,ite_true] at *
    exact done_
  | cons y ys' =>
    obtain ⟨v,d,run,heap,pos,a,b,save⟩ := compare_exec (s:=u) 31 (by decide) (by decide) src.1 src.2.2.1 xp rfl
    have cond : (Comparison.equal 31 5).target u=some false := by simp [Comparison.target,u,Store.put,Incidence.head,null]
    simp only [Script.exec,cond,Option.bind_some,Bool.false_eq_true,ite_false,run]
    have keep (k : Reg) (h : k≠18) (i : k≠30) (j : k≠31) : v.reg k=s.reg k :=
      (save k h i j).trans (Function.update_of_ne j ..)
    by_cases eq : x.2=y.2
    · refine ⟨v.put 18 .nil,?_,heap,by simp [selected,repeated,eq,signal,Store.put],fun k h i j => (Function.update_of_ne h ..).trans (keep k h i j)⟩
      simp [Comparison.target,a,b,eq,assign,Script.exec,Atom.exec,Assignment.eval]
    · obtain ⟨t,done_,th,val,regs⟩ := choose_exec (s:=v) x ys ((keep 36 (by decide) (by decide) (by decide)).trans xp)
        (heap ▸ src.1) ((keep 38 (by decide) (by decide) (by decide)).trans yp) (heap ▸ domain)
        ((keep 5 (by decide) (by decide) (by decide)).trans null)
      refine ⟨t,?_,th.trans heap,by simpa [selected,repeated,eq] using val,fun k c i j => (regs k c i j).trans (keep k c i j)⟩
      have test : (Comparison.equal 30 31).target v=some false := by simp [Comparison.target,a,b,pos.ne',eq]
      simpa only [test,Option.bind_some,Bool.false_eq_true,ite_false] using done_

/-- The trace of the merge, in increasing stream order. -/
def minus : List Row → List Row → List Row
  | [],_ => []
  | x::xs,[] => x::xs
  | x::xs,y::ys => if x.2<y.2 then x::minus xs (y::ys) else if y.2<x.2 then minus (x::xs) ys else minus xs (y::ys)
termination_by xs ys => xs.length+ys.length

def Ordered (xs : List Row) := xs.Pairwise (fun a b => a.2 ≤ b.2)

theorem minus_mem (xs ys : List Row) (ox : Ordered xs) (oy : Ordered ys) (q : Row) :
    q ∈ minus xs ys ↔ q∈xs ∧ ∀ y∈ys, q.2≠y.2 := by
  fun_induction minus xs ys with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys lt ih =>
    rw [List.mem_cons,ih (List.pairwise_cons.mp ox).2 oy]
    have off (z) (m : z∈y::ys) : x.2≠z.2 := by
      rcases List.mem_cons.mp m with rfl|h
      · exact lt.ne
      · exact (lt.trans_le ((List.pairwise_cons.mp oy).1 z h)).ne
    simp only [List.mem_cons]
    grind
  | case4 x xs y ys _ lt ih =>
    rw [ih ox (List.pairwise_cons.mp oy).2]
    have off (m : q∈x::xs) : q.2≠y.2 := by
      rcases List.mem_cons.mp m with rfl|h
      · exact lt.ne'
      · exact (lt.trans_le ((List.pairwise_cons.mp ox).1 q h)).ne'
    simp only [List.mem_cons]
    grind
  | case5 x xs y ys a b ih =>
    rw [ih (List.pairwise_cons.mp ox).2 oy]
    have eq : x.2=y.2 := le_antisymm (le_of_not_gt b) (le_of_not_gt a)
    simp only [List.mem_cons]
    grind

/-- The registers shared with the surrounding bridge program. -/
def Stable (s t : Mem) := ∀ k : Reg, k∉[18,20,30,31,36,37,38] → t.reg k=s.reg k

structure Ready (s : Mem) (xs ys : List Row) (acc : List ℕ) : Prop where
  src : Stream s.heap xs
  other : Stream s.heap ys
  fresh : (xs.map Prod.fst ++ acc).Nodup
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  current : s.reg 36=Incidence.head xs
  against : s.reg 38=Incidence.head ys
  flag : s.reg 37=.scalar (if s.reg 36=.nil then 0 else 1)
  out : s.reg 20=nextAt acc .nil
  chain : Links s.heap 4 acc .nil

def Frame (s t : Mem) (xs : List Row) := ∀ a f, a ∉ xs.map Prod.fst ∨ f≠4 → read t.heap a f=read s.heap a f

private theorem take_step {s : Mem} (x : Row) (xs ys : List Row) (acc : List ℕ) (r : Ready s (x::xs) ys acc)
    (take : selected x xs ys≠.advance) :
    let next := enqueue (selected x xs ys=.emit) x.1 acc
    ∃ t, tick.exec s=some t ∧ Ready t xs ys next ∧ t.heap.keys=s.heap.keys ∧ Stable s t ∧ Frame s t [x] := by
  obtain ⟨u,pick,heap,mark,regs⟩ := classify_exec x xs ys r.current r.src r.against r.other r.nil_
  have keep (k : Reg) (hk : k∉[18,30,31]) : u.reg k=s.reg k := regs k (fun h => hk (by simp [h]))
    (fun h => hk (by simp [h])) (fun h => hk (by simp [h]))
  have val : u.reg 18=(if selected x xs ys=.emit then .ptr x.1 else .nil) := by
    rw [mark]; cases h : selected x xs ys <;> simp_all [signal]
  have neg : (Comparison.equal 18 19).target u=some false := by
    rw [Comparison.target,val,(keep 19 (by decide)).trans r.zero];split <;> rfl
  have fresh : x.1∉acc := fun m => (List.nodup_cons.mp r.fresh).1 (List.mem_append_right _ m)
  obtain ⟨t,next,keys,here,flag,out,link,field,port⟩ := nextRow_exec u x.1 (Incidence.head xs) acc (selected x xs ys=.emit)
    ((keep 36 (by decide)).trans r.current) (heap ▸ r.src.2.1) ((keep 5 (by decide)).trans r.nil_)
    ((keep 20 (by decide)).trans r.out) val (heap ▸ r.chain) fresh
  have same : Frame s t [x] := fun a f h => (field a f (h.imp_left (fun ne eq => ne (by simp [eq])))).trans (heap ▸ rfl)
  have unchanged (k : Reg) (hk : k∉[18,20,30,31,36,37]) : t.reg k=s.reg k := (port k
    (fun h => hk (by simp [h])) (fun h => hk (by simp [h])) (fun h => hk (by simp [h]))).trans
      (keep k (fun h => hk (by simp_all [List.mem_cons])))
  refine ⟨t,by simp [tick,Script.exec,pick,neg,next],⟨Stream.copy (fun a f h => same a f (.inr h)) r.src.2.2,
    Stream.copy (fun a f h => same a f (.inr h)) r.other,?_,(unchanged 5 (by decide)).trans r.nil_,
    (unchanged 19 (by decide)).trans r.zero,here,(unchanged 38 (by decide)).trans r.against,
    by rw [here,flag],out,link⟩,keys.trans (congrArg _ heap),fun k h => unchanged k (fun m => h (by simp_all [List.mem_cons])),same⟩
  by_cases emit : selected x xs ys=.emit
  · simp only [enqueue,ite_eq_left emit]
    simpa [List.append_assoc] using (List.Perm.nodup_iff (List.perm_middle.symm : (x.1::(xs.map Prod.fst ++ acc)).Perm (xs.map Prod.fst ++ x.1::acc))).mp r.fresh
  · simpa [enqueue,emit] using (List.nodup_cons.mp r.fresh).2

private theorem advance_step {s : Mem} (x : Row) (xs : List Row) (y : Row) (ys : List Row) (acc : List ℕ)
    (r : Ready s (x::xs) (y::ys) acc) (advance : selected x xs (y::ys)=.advance) :
    ∃ t, tick.exec s=some t ∧ Ready t (x::xs) ys acc ∧ t.heap=s.heap ∧ Stable s t := by
  obtain ⟨u,pick,heap,mark,regs⟩ := classify_exec x xs (y::ys) r.current r.src r.against r.other r.nil_
  have yes : (Comparison.equal 18 19).target u=some true := by
    simp [Comparison.target,mark,advance,signal,(regs 19 (by decide) (by decide) (by decide)).trans r.zero]
  let t := u.put 38 (Incidence.head ys)
  have step : (load 38 1 38 : Code).exec u=some t :=
    read_exec ((regs 38 (by decide) (by decide) (by decide)).trans r.against) (heap ▸ r.other.2.1)
  have keep (k : Reg) (hk : k∉[18,30,31,38]) : t.reg k=s.reg k := (Function.update_of_ne (fun e => hk (by simp [e])) ..).trans
    (regs k (fun e => hk (by simp [e])) (fun e => hk (by simp [e])) (fun e => hk (by simp [e])))
  exact ⟨t,by simp [tick,Script.exec,pick,yes,step],⟨heap ▸ r.src,heap ▸ r.other.2.2,r.fresh,
    (keep 5 (by decide)).trans r.nil_,(keep 19 (by decide)).trans r.zero,(keep 36 (by decide)).trans r.current,rfl,
    by rw [keep 37 (by decide),keep 36 (by decide),r.flag],(keep 20 (by decide)).trans r.out,heap ▸ r.chain⟩,
    heap,fun k h => keep k (fun m => h (by simp_all [List.mem_cons]))⟩

private theorem process (s : Mem) (xs ys : List Row) (acc : List ℕ) (ready : Ready s xs ys acc) :
    let rows := ((minus (uniqueRows xs) ys).map Prod.fst).reverse ++ acc
    ∃ t, loop.Runs s t ((tick.cost+2)*(xs.length+ys.length)+1) s.size ∧
      t.heap.keys=s.heap.keys ∧ t.reg 20=nextAt rows .nil ∧ Links t.heap 4 rows .nil ∧ Stable s t ∧ Frame s t xs := by
  cases xs with
  | nil =>
    have stop : (Comparison.less 19 37).target s=some false := by
      simp [Comparison.target,ready.zero,ready.flag,ready.current,Incidence.head]
    refine ⟨s,(Routine.while_done (reg := 5) (body := tick.code 5) stop).mono (by omega) le_rfl,
      rfl,by simpa [uniqueRows,minus] using ready.out,by simpa [uniqueRows,minus] using ready.chain,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons x xs =>
    have go : (Comparison.less 19 37).target s=some true := by
      norm_num [Comparison.target,ready.zero,ready.flag,ready.current,Incidence.head]
    by_cases advance : selected x xs ys=.advance
    · cases ys with
      | nil => simp [selected,action] at advance; split at advance <;> contradiction
      | cons y ys =>
        obtain ⟨u,step,r,heap,regs⟩ := advance_step x xs y ys acc ready advance
        obtain ⟨t,tail,keys,out,links,stable,frame⟩ := process u (x::xs) ys acc r
        have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
        have run := Routine.while_step go (Script.sound _ 5 step).1 tail
        have rep : repeated x xs = false := by cases h : repeated x xs <;> simp_all [selected]
        have lt : y.2<x.2 := by by_contra h; by_cases lt : x.2<y.2 <;> simp [selected,rep,action,h,lt] at advance
        have eq : minus (uniqueRows (x::xs)) (y::ys)=minus (uniqueRows (x::xs)) ys := by
          simp only [uniqueRows,rep,Bool.false_eq_true,ite_false]; rw [minus]; simp [lt,lt.asymm]
        exact ⟨t,run.mono (by simp only [List.length_cons]; ring_nf; omega) (by simp [sz]),keys.trans (congrArg _ heap),
          eq ▸ out,eq ▸ links,fun k h => (stable k h).trans (regs k h),fun a f h => (frame a f h).trans (heap ▸ rfl)⟩
    · let a := enqueue (selected x xs ys=.emit) x.1 acc
      obtain ⟨u,step,r,keys,regs,one⟩ := take_step x xs ys acc ready advance
      obtain ⟨t,tail,keys',out,links,stable,frame⟩ := process u xs ys a r
      have sz : u.size=s.size := congrArg Finset.card keys
      have run := Routine.while_step go (Script.sound _ 5 step).1 tail
      have eq : ((minus (uniqueRows (x::xs)) ys).map Prod.fst).reverse ++ acc = ((minus (uniqueRows xs) ys).map Prod.fst).reverse ++ a := by
        cases rep : repeated x xs with
        | true => simp [uniqueRows,rep,selected,a,enqueue]
        | false =>
          simp only [uniqueRows,rep,Bool.false_eq_true,ite_false]
          cases ys with
          | nil => cases e : uniqueRows xs <;> simp [minus,a,enqueue,action,selected,rep]
          | cons y ys =>
            by_cases lt : x.2<y.2
            · rw [minus]; simp [lt,a,enqueue,selected,rep,action]
            · have ge : ¬y.2<x.2 := fun h => advance (by simp [selected,rep,action,lt,h])
              rw [minus]; simp [lt,ge,a,enqueue,selected,rep,action]
      refine ⟨t,run.mono (by simp only [List.length_cons]; ring_nf; omega) (by simp [sz]),keys'.trans keys,
        eq ▸ out,eq ▸ links,fun k h => (stable k h).trans (regs k h),?_⟩
      intro b f h
      exact (frame b f (h.imp_left (fun ne hx => ne (List.mem_cons_of_mem _ hx)))).trans
        (one b f (h.imp_left (fun ne hx => ne (List.mem_cons.mpr (.inl (List.mem_singleton.mp hx))))))
termination_by xs.length+ys.length
decreasing_by all_goals simp_wf; subst_vars; simp

theorem unique_sublist (xs : List Row) : (uniqueRows xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih => cases h : repeated x xs <;> simp [uniqueRows,h,ih.cons x,ih.cons_cons x]

/-- Run the physical merge on two resident ordered column streams.
It emits exactly those first-stream addresses whose column occurs
nowhere on the other stream, in reverse order on field four. -/
theorem run (s : Mem) (xs ys : List Row) (ox : Ordered xs) (oy : Ordered ys)
    (front : Stream s.heap xs) (other : Stream s.heap ys) (nd : (xs.map Prod.fst).Nodup)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (current : s.reg 36=Incidence.head xs)
    (against : s.reg 38=Incidence.head ys) (out : s.reg 20=.nil) :
    ∃ t, program.Runs s t ((tick.cost+2)*(xs.length+ys.length)+4) s.size ∧ t.heap.keys=s.heap.keys ∧
      t.reg 20=nextAt ((minus (uniqueRows xs) ys).map Prod.fst).reverse .nil ∧ Links t.heap 4 ((minus (uniqueRows xs) ys).map Prod.fst).reverse .nil ∧
      Stable s t ∧ Frame s t xs ∧ ∀ q, q ∈ minus (uniqueRows xs) ys ↔ q∈uniqueRows xs ∧ ∀ y∈ys, q.2≠y.2 := by
  let u := s.put 37 (.scalar (if s.reg 36=.nil then 0 else 1))
  have start : testCursor.exec s=some u := by simpa only [nil_] using tested s
  have r : Ready u xs ys [] := ⟨front,other,by simpa using nd,nil_,zero,current,against,rfl,out,trivial⟩
  obtain ⟨t,tail,keys,root,links,regs,field⟩ := process u xs ys [] r
  have run := Routine.seq_runs 5 (Script.sound _ 5 start).1 tail
  refine ⟨t,run.mono (by change 2+1+(_+1)≤_+4; omega) (by change max s.size s.size≤s.size; simp),keys,
    by simpa using root,by simpa using links,fun k h => (regs k h).trans (Function.update_of_ne (fun e => h (by simp [e])) ..),
    field,minus_mem (uniqueRows xs) ys (ox.sublist (unique_sublist xs)) oy⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference

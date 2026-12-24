module
public import DCH.Unified.Merger.Splitter.ClosedState
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

def pivotStep : Micro := .seqList [.copy 21 1,.read 21 lowField 2,.read 21 payloadField 3,.const 1 29]

variable {s : Mem} {xs : List Item} {p : ℕ} {a f : Rows}

theorem pivot_runs (o : OpenTreeRep s xs p a f) {m : Item} {i : ℕ}
    (ptrEq : s.reg 21 = .ptr m.addr) (idx : s.reg 15 = num i)
    (row : ∃ r, s.heap.lookup m.addr = some r ∧ r lowField = .scalar m.key ∧ r payloadField = m.payload) :
    ∃ t, (pivotStep.toRoutine 27).Runs s t 7 s.size ∧ OpenTreeRep t xs p a f ∧
      t.reg 29 = .scalar 1 ∧ t.reg 1 = .ptr m.addr ∧ t.reg 21 = .ptr m.addr ∧ t.reg 15 = num i ∧
      t.reg 2 = .scalar m.key ∧ t.reg 3 = m.payload ∧ t.reg 30 = s.reg 30 ∧ t.reg 31 = s.reg 31 := by
  obtain ⟨r,lk,key,pay⟩ := row
  let t := (((s.put 1 (.ptr m.addr)).put 2 (.scalar m.key)).put 3 m.payload).put 29 (.scalar 1)
  have run : (pivotStep.toRoutine 27).Runs s t 7 s.size :=
    (Step.sound _ _ (by simp +decide [pivotStep,Step.seqList,Step.exec,ptrEq,lk,key,pay,t,Store.put])).1
  have k : Fixed s t := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp [t,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  refine ⟨t,run,k.rep o,?_⟩
  simp +decide [t,Store.put,ptrEq,idx]

def finishCode := branch 21 27 (liftCode sealCode) (liftCode (pivotStep.toRoutine 27))
def queryTreeRoutine (oracle : Program) :=
  seq (liftCode unsealCode) (seq (scanCode oracle) finishCode)

/-- The rank maintained by the scalar cursor agrees with every budget of
the division-free replay, including all failed trials before success.
The saved cursor eliminates the need to materialize the old coloring. -/
def ReplayRank {n : ℕ} (old c : ProtectedColoring n) (i : ℕ) :=
  ∃ need ≤ 2*SplitterTree.limit n i+3, ∀ k : ℕ, 0 < k →
    (Replay.execute old.inspect c.inspect (Replay.powers (k+1)) k (.old (Replay.start n)) none).1 =
      if need ≤ k then some i else none

theorem replay_rank {n i : ℕ} {old c : ProtectedColoring n} {st : OracleArray.State old}
    (hist : Replay.ValidHistory st) (hm : old.Shrinks c) (read : OracleArray.Oracle c)
    {hit : c.Uncolored i} (eq : ((st.shrink hm).query read).reply = .split i hit) :
    ReplayRank old c i := by
  obtain ⟨need,path,lim,_⟩ := Replay.success hist hm read eq
  refine ⟨need,lim,fun k pos => ?_⟩
  have x : Replay.Agrees n (Replay.radius k) old.inspect old.inspect := fun _ _ => rfl
  have y : Replay.Agrees n (Replay.radius k) c.inspect c.inspect := fun _ _ => rfl
  rw [(Replay.no_division pos hm x y).2.1]
  exact path.try (n:=n) (j:=k) (m:=0) (by simp [Replay.Mode.position,Replay.start,Replay.Near])
    (by simpa using x) (by simpa using y)

/-- Also covers a downstream split whose cost is proportional to the
smaller side when the pivot does not coincide with a subtree boundary. -/
def splitAllowance (n i : ℕ) := min i (n+1-i)+1

theorem limit_le_allowance (n i : ℕ) : SplitterTree.limit n i ≤ splitAllowance n i :=
  Nat.succ_le_succ (Nat.log2_le_self _)

theorem distance_le_allowance (n i : ℕ) :
    1 + min (i-1) (n-(i-1)) ≤ splitAllowance n i := by
  unfold splitAllowance
  omega

def TreeReply (scale : ℕ) (xs : List Item) (old c : ProtectedColoring xs.length)
    (t : Mem) (f : Rows) (q due : ℕ) :=
  (t.reg 29 = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧ due = 0 ∧
    ∃ h, t.heap = h ∪ f ∧ h.Disjoint f ∧ ClosedTreeRep scale (t.reg 0) xs c q h) ∨
  (t.reg 29 = .scalar 1 ∧ ∃ i m p a, c.Uncolored i ∧ 0 < i ∧ i ≤ xs.length ∧
    xs[i-1]? = some m ∧ t.reg 1 = .ptr m.addr ∧ t.reg 21 = .ptr m.addr ∧
    t.reg 15 = num i ∧ t.reg 2 = .scalar m.key ∧ t.reg 3 = m.payload ∧
    OpenTreeRep t xs p a f ∧ q = scale*p ∧ due = scale*splitAllowance xs.length i ∧
    ReplayRank old c i)

variable {scale phi cost : ℕ} {h : Rows} {old c : ProtectedColoring xs.length} {oracle : Program}

theorem query_base (r : ClosedTreeRep scale (s.reg 0) xs old phi h)
    (heap : s.heap = h ∪ f) (disj : h.Disjoint f) (hm : old.Shrinks c)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) xs c) :
    ∃ t q due k, Run (queryTreeRoutine oracle) s t k (f.keys.card+C scale*(1+xs.length)) ∧
      TreeReply scale xs old c t f q due ∧ k+(1+cost)*(q+due) ≤ (1+cost)*(phi+C scale) := by
  obtain ⟨u,st,p,a,init,o,red,blue,hist,ready,eq,card⟩ := unseal_runs r heap disj
  have co : Oracle oracle cost f (u.reg 4) (u.reg 5) xs c := by rw [red,blue];exact color
  let read : OracleArray.Oracle c := ⟨c.inspect,fun _ => rfl⟩
  obtain ⟨v,w,go,ov,out,fee⟩ := scan_runs o co (st.shrink hm) (by rw [Replay.shrink];exact ready) read
  have cap : s.size ≤ f.keys.card+C scale*(1+xs.length) := by
    rw [Store.size,heap,rows_union_card disj,C,Nat.add_mul]
    have := r.space
    omega
  have us := init.output_size
  have vs : v.size+12 = s.size := by
    rw [Store.size,ov.heap,rows_union_card ov.disj,Store.size,heap,rows_union_card disj,card];omega
  rw [Replay.shrink] at fee
  cases e : ((st.shrink hm).query read).reply with
  | pause next cover =>
    rw [e,answer] at out
    rw [e,saved] at fee
    obtain ⟨t,g,last,ht,d,z,b⟩ := seal_runs scale ov (hist.saved hm read e) out.2
    have run := (lifted init).seq (go.seq (Run.yes (q:=liftCode (pivotStep.toRoutine 27))
      (out.1.trans ov.null.symm) (lifted last)))
    refine ⟨t,_,0,_,run.mono le_rfl (by omega),.inl ⟨z,cover,rfl,g,ht,d,b⟩,?_⟩
    rw [eq]
    unfold potential C
    simp only [Nat.mul_add,add_zero] at fee ⊢
    omega
  | split i hit =>
    rw [e,answer] at out
    rw [e,saved] at fee
    obtain ⟨lo,hi⟩ := hit.real
    let m := xs[i-1]'(by omega)
    have addr : v.reg 21 = .ptr m.addr := out.1.trans (ptr_item lo hi)
    obtain ⟨t,last,ot,flag,pt,pt',rank',key,pay,_⟩ :=
      pivot_runs ov addr out.2 (ov.lookup (List.getElem_mem (by omega : i-1 < xs.length)))
    have run := (lifted init).seq (go.seq (Run.no (p:=liftCode sealCode) (i:=21) (j:=27)
      (by simp [addr,ov.null]) (lifted last)))
    refine ⟨t,scale*p,scale*splitAllowance xs.length i,_,run.mono le_rfl (by omega),
      .inr ⟨flag,i,m,p,a,hit,lo,hi,List.getElem?_eq_getElem (by omega),pt,pt',rank',key,pay,ot,rfl,rfl,replay_rank hist hm read e⟩,?_⟩
    have lim : splitAllowance xs.length i ≤ xs.length+1 := by unfold splitAllowance;omega
    have bound := Nat.mul_le_mul_left (1+cost) (Nat.mul_le_mul_left scale lim)
    rw [eq]
    unfold potential C
    simp only [Nat.mul_add,mul_zero] at fee bound ⊢
    omega

/-- The extra debit on success is available to the inclusive tree split. -/
theorem queryTreeRoutine_runs {s : Color.State}
    (r : ClosedTreeRep scale (s.reg (Color.port 0)) xs old phi h)
    (heap : s.heap = h ∪ f) (disj : h.Disjoint f) (hm : old.Shrinks c)
    (color : Oracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) xs c) :
    ∃ t q k, (queryTreeRoutine oracle).Runs s t k (f.keys.card+C scale*(1+xs.length)) ∧
      k+(1+cost)*q ≤ (1+cost)*(phi+C scale) ∧
      ∃ due, TreeReply scale xs old c (base t) f q due ∧
        k+(1+cost)*(q+due) ≤ (1+cost)*(phi+C scale) := by
  obtain ⟨u,q,due,k,run,out,fee⟩ := query_base (s:=base s) r heap disj hm color
  obtain ⟨e,go⟩ := run (s.extra (R:=32))
  rw [base,Store.extend_base] at go
  refine ⟨_,q,k,go,?_,due,by rw [base,Store.base_extend];exact out,fee⟩
  rw [Nat.mul_add] at fee
  omega

end DCH.Unified.Merger.Splitter.ClosedTree

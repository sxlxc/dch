module

public import DCH.JoinDelete.LocatorPublication
import Mathlib.Tactic

/-! Flush the newly exposed interval in a fork's physical hull list.
The right guard is a stable survivor (or null). After removing a marked
point the raw deletion returns the first replacement, or the old successor
if there was none. Thus newly exposed tombstones enter the same loop. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.TombstoneFlush
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode Finset
open ExtractorMove (Local Mem Code)
open scoped Classical

/-- The cursor belongs to this node's resident level list. This also
distinguishes its occurrence from a caller-owned return-packet copy. -/
def Occurs (h : Storage) (node : ℕ) (p : Point) (i : ℕ) :=
  ∃ (xs : List Cell) (c : Cell),SourceSplice.Thread h node xs ∧ c∈xs ∧ c.point=p ∧ c.addr=i

/-- The half-open interval is terminated by its actual right guard. -/
def Span (h : Storage) (d : Directory) (live : Point→Bool) (node : ℕ) (stop : Word) : List Point → Word → Prop
  | [],w => w=stop
  | p::ps,w => ∃ i next, w=.ptr i ∧ w≠stop ∧
    FingerTree.Code.read h i 0=some (.ptr (d.base p)) ∧ FingerTree.Code.read h i 1=some next ∧
    FingerTree.Code.read h (d.base p) 3=some (flag (d.base p) (!live p)) ∧ Occurs h node p i ∧ Span h d live node stop ps next

theorem Span.preserve {h k : Storage} {d live node stop xs w} {f : Fin 9} (fr : Preserves h k f)
    (sep : f≠0 ∧ f≠1 ∧ f≠3 ∧ f≠8)
    (s : Span h d live node stop xs w) : Span k d live node stop xs w := by
  induction xs generalizing w with
  | nil => exact s
  | cons x xs ih =>
    obtain ⟨i,q,at_,neq,id,next,mark,here,tail⟩ := s
    obtain ⟨rows,c,thread,occ,point,addr⟩ := here
    exact ⟨i,q,at_,neq,(fr.2 i 0 sep.1.symm).trans id,(fr.2 i 1 sep.2.1.symm).trans next,
      (fr.2 _ 3 sep.2.2.1.symm).trans mark,⟨rows,c,⟨thread.forward.copy (fun _ _ => fr.2 _ 1 sep.2.1.symm),
        thread.backward.copy (fun _ _ => fr.2 _ 8 sep.2.2.2.symm),thread.unique,fr.chain sep.1.symm sep.2.1.symm sep.2.1.symm thread.cells⟩,occ,point,addr⟩,ih tail⟩

/-- A single raw physical erasure at this fork. The caller supplies its
stable point base, the stopping node and the current occurrence. The
returned cursor starts the revised interval, preserving its caller's
right guard. Descendant checks and the merger supply this raw step. -/
def Raw (Q : Routine 16 9) (step : PhysicalStep σ) (rep : Storage → TraversalState σ → Prop)
    (d : Directory) (live : Point→Bool) (spent : TraversalState σ→ℕ) (cap node : ℕ) (left right : List Point) (stop : Word) :=
  ∀ (m : Mem) (a : TraversalState σ) (p : Point) (ps : List Point) (shell : ℕ),
    rep m.heap a → m.size≤cap → p∈UpperChain a.store → live p=false →
    (∃ seen, UpperChain a.store=(left++seen)++(p::ps)++right) →
    Span m.heap d live node stop (p::ps) (.ptr shell) →
    m.reg 0=.ptr (d.base p) → m.reg 1=.ptr node → m.reg 2=.ptr shell →
    m.reg 11=stop → m.reg 12=.ptr node → m.reg 13=.nil →
    ∃ (n : Mem) (b : TraversalState σ) (ticks : ℕ), Q.Runs m n ticks cap ∧
      ticks+36*(newlyVisible a.store b.store).length≤spent b-spent a ∧
      spent a≤spent b ∧ rep n.heap b ∧ step a p b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store p ∧ Span n.heap d live node stop (newlyVisible a.store b.store++ps) (n.reg 0) ∧
      n.reg 11=stop ∧ n.reg 12=.ptr node ∧ n.reg 13=.nil

/-- Attach information proved from both represented endpoints of the
physical single erasure, keeping the execution and cursor unchanged. -/
theorem Raw.withCertificate {Q : Routine 16 9} {step cert : PhysicalStep σ} {rep d live spent cap node left right stop}
    (raw : Raw Q step rep d live spent cap node left right stop)
    (prove : ∀ h k a p b,rep h a → rep k b → p∈UpperChain a.store →
      step a p b (newlyVisible a.store b.store) → cert a p b (newlyVisible a.store b.store)) :
    Raw Q (fun a p b L => step a p b L ∧ cert a p b L) rep d live spent cap node left right stop := by
  intro m a p ps shell old size hit dead scope_ span base root slot guard_ target null
  obtain ⟨n,b,ticks,run,fee,mon,state,one,rest⟩ := raw m a p ps shell old size hit dead scope_ span base root slot guard_ target null
  exact ⟨n,b,ticks,run,fee,mon,state,⟨one,prove _ _ a p b old state hit one⟩,rest⟩

def LocalRaw (Q : Routine 10 9) (step : PhysicalStep σ) (rep : Storage → TraversalState σ → Prop)
    (d : Directory) (live : Point→Bool) (spent : TraversalState σ→ℕ) (cap node : ℕ) :=
  ∀ (m : Local) (a : TraversalState σ) (p : Point) (ps : List Point) (shell : ℕ) (stop : Word),
    rep m.heap a → m.size≤cap → p∈UpperChain a.store → live p=false →
    Span m.heap d live node stop (p::ps) (.ptr shell) →
    m.reg 0=.ptr (d.base p) → m.reg 1=.ptr node → m.reg 2=.ptr shell →
    ∃ (n : Local) (b : TraversalState σ) (ticks : ℕ), Q.Runs m n ticks cap ∧
      ticks+36*(newlyVisible a.store b.store).length≤spent b-spent a ∧
      spent a≤spent b ∧ rep n.heap b ∧ step a p b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store p ∧ Span n.heap d live node stop (newlyVisible a.store b.store++ps) (n.reg 0)

/-- A smaller raw routine satisfies the full calling convention by leaving
the upper register bank available to its caller. -/
theorem localRaw_bank {Q : Routine 10 9} {step : PhysicalStep σ} {rep d live spent cap node left right stop}
    (local_ : LocalRaw Q step rep d live spent cap node) : Raw (Q.bank 6) step rep d live spent cap node left right stop := by
  intro m a p ps i st sz hit dead_ _ span base root slot right node_ zero
  obtain ⟨k,b,ticks,go,charge,mon,ok,one,del,r⟩ := local_ (Store.base (K:=6) m) a p ps i stop st sz hit dead_ span base root slot
  have call := Q.bank_runs (Store.extra (R:=10) (K:=6) m) go
  rw [Store.extend_base] at call
  exact ⟨_,b,ticks,call,charge,mon,ok,one,del,r,right,node_,zero⟩

def check : Code := .branch (.equal 10 11) (assign (.copy 13 14)) (assign (.copy 12 14))
def warm : Code := .seq (assign (.clear 13)) check
def inspect : Code := ops [.read 10 0 0,.read 0 3 3,.read 10 1 15]
def args : Code := ops [.assignment (.copy 12 1),.assignment (.copy 10 2)]
def dead (Q : Routine 16 9) : Routine 16 9 := .seq 0 (args.code 0)
  (.seq 0 Q ((assign (.copy 0 10) : Code).code 0))
def dispatch (Q : Routine 16 9) : Routine 16 9 := .branch (.equal 3 13) ((assign (.copy 15 10) : Code).code 0) (dead Q)
def visit (Q : Routine 16 9) : Routine 16 9 := .seq 0 (inspect.code 0) (.seq 0 (dispatch Q) (check.code 0))
def walk (Q : Routine 16 9) : Routine 16 9 := .repeatWhile (.equal 14 12) 0 (visit Q)
def program (Q : Routine 16 9) : Routine 16 9 := .seq 0 (warm.code 0) (walk Q)

private theorem check_exec (m : Mem) (node : ℕ) (null : m.reg 13=.nil) (root : m.reg 12=.ptr node) :
    check.exec m=some (m.put 14 (if m.reg 10=m.reg 11 then .nil else .ptr node)) := by
  by_cases eq : m.reg 10=m.reg 11 <;> simp [check,Script.exec,Comparison.target,eq,assign,Atom.exec,Assignment.eval,null,root]

/-- A cleaned concatenation splits at the same old right guard. This lets
a single native loop realize the nested clean calls in the logical model. -/
private theorem split_clean {step : PhysicalStep σ} {live s t L a output visits deaths generated}
    (c : CleanRun step live s L a t output visits deaths generated) (X Y : List Point) (cut : L=X++Y) :
    ∃ u mid v d g w e k, CleanRun step live s X a u mid v d g ∧ CleanRun step live u Y mid t output w e k ∧
      visits=v+w ∧ deaths=d+e ∧ generated=g+k := by
  induction c generalizing X Y with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp cut.symm
    exact ⟨_,_,0,0,0,0,0,0,.nil,.nil,rfl,rfl,rfl⟩
  | keep alive tail ih =>
    cases X with
    | nil => exact ⟨_,_,0,0,0,_,_,_,.nil,cut ▸ CleanRun.keep alive tail,by simp,by simp,by simp⟩
    | cons p ps =>
      obtain ⟨rfl,eq⟩ := List.cons.inj cut
      obtain ⟨u,mid,v,d,g,w,e,k,left,right,cv,cd,cg⟩ := ih ps Y eq
      exact ⟨u,mid,v+1,d,g,w,e,k,.keep alive left,right,by omega,cd,cg⟩
  | drop marked raw inside tail _ ih =>
    cases X with
    | nil => exact ⟨_,_,0,0,0,_,_,_,.nil,cut ▸ CleanRun.drop marked raw inside tail,by simp,by simp,by simp⟩
    | cons p ps =>
      obtain ⟨rfl,eq⟩ := List.cons.inj cut
      obtain ⟨u,mid,v,d,g,w,e,k,left,right,cv,cd,cg⟩ := ih ps Y eq
      exact ⟨u,mid,_,_,_,w,e,k,.drop marked raw inside left,right,by omega,by omega,by omega⟩

private structure Done {σ} (Q : Routine 16 9) (step : PhysicalStep σ) (rep : Storage→TraversalState σ→Prop)
    (live : Point→Bool) (spent : TraversalState σ→ℕ) (cap node : ℕ) (stop : Word)
    (s n : Mem) (a b : TraversalState σ) (A B pending acc answer : List Point) (v d g : ℕ) : Prop where
  run : ∃ ticks,(walk Q).Runs s n ticks cap ∧ ticks+8*answer.length≤36*pending.length+1+(spent b-spent a)
  clock : spent a≤spent b
  state : rep n.heap b
  finish : n.reg 10=stop
  target : n.reg 12=.ptr node
  trace : CleanRun step live a pending acc b (answer.reverse++acc) v d g
  hull : UpperChain b.store=A++answer++B
  alive : ∀ p∈answer,live p=true
  shrink : b.store⊆a.store
  keep : ∀ p∈a.store,live p=true → p∈b.store

private theorem walk_runs {Q : Routine 16 9} {step : PhysicalStep σ} {rep d live spent cap node left}
    (m : Mem) (a : TraversalState σ)
    (A B ps acc : List Point) (stop : Word) (raw : Raw Q step rep d live spent cap node left B stop)
    (passed : ∃ seen,A=left++seen) (state : rep m.heap a) (size : m.size≤cap)
    (order : UpperChain a.store=A++ps++B) (span : Span m.heap d live node stop ps (m.reg 10))
    (right : m.reg 11=stop) (target : m.reg 12=.ptr node) (nil_ : m.reg 13=.nil)
    (mark : m.reg 14=if m.reg 10=stop then .nil else .ptr node) :
    ∃ n b answer v e g, Done Q step rep live spent cap node stop m n a b A B ps acc answer v e g := by
  cases hPending : ps with
  | nil =>
    rw [hPending] at span order
    have eq : m.reg 10=stop := span
    have halt : (Comparison.equal 14 12).target m=some false := by simp [Comparison.target,mark,eq,target]
    exact ⟨m,a,[],0,0,0,⟨1,(Routine.while_done (reg:=0) (body:=visit Q) halt).mono le_rfl size,by simp⟩,
      le_rfl,state,eq,target,by simpa using (CleanRun.nil (s:=a) (acc:=acc)),by simpa using order,by simp,Subset.rfl,fun _ h _ => h⟩
  | cons p ps =>
    rw [hPending] at span order
    obtain ⟨i,next,ptr,ne,base,nxt,bit,here,rest⟩ := span
    have hit : p∈UpperChain a.store := by rw [order];simp
    have go : (Comparison.equal 14 12).target m=some true := by simp [Comparison.target,mark,ne,target]
    obtain ⟨row,lk,id⟩ := fetch base
    have next_ : row 1=next := by simpa [FingerTree.Code.read,lk] using nxt
    obtain ⟨br,bl,dead_⟩ := fetch bit
    let flag_ := flag (d.base p) (!live p)
    let u := ((m.put 0 (.ptr (d.base p))).put 3 flag_).put 15 next
    have peek : inspect.exec m=some u := by simp [inspect,ops,Script.exec,Atom.exec,ptr,lk,id,next_,bl,dead_,u,flag_,Store.put,Function.update]
    have progress {w n : Mem} {ticks bodyTime}
        (branch : (dispatch Q).Runs u w bodyTime cap)
        (sz : w.size≤cap) (r : w.reg 11=stop) (atNode : w.reg 12=.ptr node) (null : w.reg 13=.nil)
        (tail : (walk Q).Runs (w.put 14 (if w.reg 10=stop then .nil else .ptr node)) n ticks cap) :
        (walk Q).Runs m n (12+bodyTime+ticks) cap := by
      have done_ := check_exec w node null atNode
      rw [r] at done_
      have one := Routine.seq_runs 0 (inspect.sound 0 peek).1 (Routine.seq_runs 0 branch (check.sound 0 done_).1)
      refine (Routine.while_step go one tail).mono ?_ ?_
      · change 6+1+(bodyTime+1+2)+2+ticks≤_
        omega
      · change max (max m.size (max m.size (max cap w.size))) (max w.size cap) ≤ cap
        omega
    cases status : live p with
    | true =>
      let w := u.put 10 next
      let z := w.put 14 (if w.reg 10=stop then .nil else .ptr node)
      have ck : (Comparison.equal 3 13).target u=some true := by simp [Comparison.target,u,Store.put,Function.update,flag_,status,flag,nil_]
      have shift : (assign (.copy 15 10) : Code).exec u=some w := by simp [assign,Script.exec,Atom.exec,Assignment.eval,w,u,Store.put]
      have branch : (dispatch Q).Runs u w 2 cap := (Routine.branch_runs (Q:=dead Q) ck ((assign (.copy 15 10) : Code).sound 0 shift).1).mono le_rfl (by simp;exact size)
      have order' : UpperChain a.store=(A++[p])++ps++B := by simpa using order
      obtain ⟨n,b,ans,v,e,g,more⟩ := walk_runs z a (A++[p]) B ps (p::acc) stop raw
        (by obtain ⟨seen,rfl⟩ := passed;exact ⟨seen++[p],List.append_assoc ..⟩) state size order' rest
        right target nil_ (by simp [z,Store.put,Function.update])
      obtain ⟨ticks,run,charge⟩ := more.run
      refine ⟨n,b,p::ans,v+1,e,g,⟨_,progress branch size right target nil_ run,by simp only [List.length_cons];omega⟩,
        more.clock,more.state,more.finish,more.target,?_,?_,?_,more.shrink,more.keep⟩
      · simpa [List.reverse_cons] using CleanRun.keep status more.trace
      · simpa using more.hull
      · simpa using And.intro status more.alive
    | false =>
      let w := (u.put 1 (.ptr node)).put 2 (.ptr i)
      have ck : (Comparison.equal 3 13).target u=some false := by simp [Comparison.target,u,Store.put,Function.update,flag_,flag,status,nil_]
      have ar : args.exec u=some w := by simp [args,ops,Script.exec,Atom.exec,Assignment.eval,show u.reg 12=.ptr node from target,show u.reg 10=.ptr i from ptr,w,Store.put,Function.update]
      obtain ⟨k,b,time,del,bill,tick,sb,one,shr,span',right',target',nil'⟩ := raw w a p ps i state size hit status
        (by obtain ⟨seen,rfl⟩ := passed;exact ⟨seen,order⟩)
        ⟨i,next,rfl,ptr ▸ ne,base,nxt,bit,here,rest⟩ (by simp [w,u,Store.put,Function.update])
        (by simp [w,Store.put,Function.update]) (by simp [w,Store.put]) right target nil_
      let j := k.put 10 (k.reg 0)
      let z := j.put 14 (if j.reg 10=stop then .nil else .ptr node)
      have copy : (assign (.copy 0 10) : Code).exec k=some j := rfl
      have branch := Routine.branch_runs (P:=(assign (.copy 15 10) : Code).code 0) ck (Routine.seq_runs 0 (args.sound 0 ar).1
        (Routine.seq_runs 0 del ((assign (.copy 0 10) : Code).sound 0 copy).1))
      have taken : (dispatch Q).Runs u j (8+time) cap :=
        branch.mono (by change 4+1+(_+1+1)+1≤_;omega) (by change max m.size (max m.size (max cap k.size))≤_;have := del.output_size;omega)
      let fresh := newlyVisible a.store b.store
      have order' : UpperChain b.store=A++(fresh++ps)++B := by
        simpa [List.append_assoc,fresh] using shr.splice (show UpperChain a.store=A++p::(ps++B) by simpa using order)
      have smaller : b.store.card<a.store.card := card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
        ⟨shr.subset,fun eq => shr.absent (eq ▸ upperVertices_subset _ (mem_upperChain.mp hit))⟩
      obtain ⟨n,t,ans,v,e,g,tail⟩ := walk_runs z b A B (fresh++ps) acc stop raw passed sb del.output_size order' span'
        right' target' nil' (by simp [z,Store.put,Function.update])
      obtain ⟨mid,acc',vv,dd,gg,ww,ee,kk,inside,rest_,cv,cd,cg⟩ := split_clean tail.trace fresh ps rfl
      have flush := CleanRun.drop status one inside rest_
      obtain ⟨ticks,run,charge⟩ := tail.run
      change time+36*fresh.length≤_ at bill
      have mon := tail.clock
      refine ⟨n,t,ans,v+1,e+1,g+fresh.length,⟨_,progress taken del.output_size right' target' nil' run,?_⟩,tick.trans tail.clock,tail.state,tail.finish,tail.target,?_,tail.hull,tail.alive,tail.shrink.trans shr.subset,?_⟩
      · simp only [List.length_cons,List.length_append] at charge ⊢;omega
      · simpa only [cv,cd,cg,add_assoc] using flush
      · intro q hq alive;exact tail.keep q (shr.preserve q hq (fun eq => by simp_all) (.inl alive)) alive
termination_by (a.store.card, ps.length)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (by assumption) | exact Prod.Lex.right _ (by simp [hPending])

/-- Clean the entire newly exposed interval, including tombstones exposed by
earlier erasures in that interval. Each input or newly returned locator is
visited once. The charge inside raw subtree calls telescopes separately. -/
theorem program_runs {Q : Routine 16 9} {step : PhysicalStep σ} {rep d live spent cap node}
    (m : Mem) (a : TraversalState σ)
    (A B pending : List Point) (stop : Word) (raw : Raw Q step rep d live spent cap node A B stop) (state : rep m.heap a) (size : m.size≤cap)
    (order : UpperChain a.store=A++pending++B) (span : Span m.heap d live node stop pending (m.reg 10))
    (right : m.reg 11=stop) (target : m.reg 12=.ptr node) :
    ∃ n b answer v deaths generated ticks,
      (program Q).Runs m n ticks cap ∧ ticks+8*answer.length≤36*pending.length+6+(spent b-spent a) ∧
      spent a≤spent b ∧ rep n.heap b ∧ n.reg 10=stop ∧ n.reg 12=.ptr node ∧
      CleanRun step live a pending [] b answer.reverse v deaths generated ∧
      v=pending.length+generated ∧ UpperChain b.store=A++answer++B ∧
      (∀ p∈answer,live p=true) ∧ b.store⊆a.store ∧ (∀ p∈a.store,live p=true → p∈b.store) := by
  let u := m.put 13 .nil
  let z := u.put 14 (if m.reg 10=stop then .nil else .ptr node)
  have chk := check_exec u node (by simp [u,Store.put]) target
  have setup : warm.exec m=some z := by simpa [warm,assign,Script.exec,Atom.exec,Assignment.eval,u,z,Store.put,Function.update,right] using chk
  obtain ⟨n,b,answer,v,e,g,res⟩ := walk_runs z a A B pending [] stop raw ⟨[],by simp⟩ state size order span right target
    (by simp [z,u,Store.put,Function.update]) (by simp [z,u,Store.put,Function.update])
  have num := res.trace.counts.1
  obtain ⟨ticks,run,charge⟩ := res.run
  refine ⟨n,b,answer,v,e,g,_,(Routine.seq_runs 0 (warm.sound 0 setup).1 run).mono le_rfl (max_le size le_rfl),?_,res.clock,res.state,
    res.finish,res.target,by simpa using res.trace,num,res.hull,res.alive,res.shrink,res.keep⟩
  change 4+1+ticks+8*answer.length≤_;omega

end DCH.JoinDelete.Physical.TombstoneFlush

module

public import DCH.JoinDelete.LocatorStack
import Mathlib.Tactic

/-! Publish the downward and upward occurrence links for the guarded
interval just installed at a fork. Each shell becomes the top of its
point's stack and records the fork to which it belongs. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorStack
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical

def region (slots : Point→List ℕ) (c : Cell) := c.addr::c.base::slots c.point

def Independent (slots : Point→List ℕ) (xs : List Cell) :=
  xs.Pairwise fun c e => (region slots c).Disjoint (region slots e)

structure Before (h : Storage) (slots : Point→List ℕ) (c : Cell) : Prop where
  stack : Stack h c.base (slots c.point)
  fresh : c.addr∉c.base::slots c.point
  base : FingerTree.Code.read h c.addr 0=some (.ptr c.base)

structure After (h : Storage) (slots : Point→List ℕ) (node : ℕ) (c : Cell) : Prop where
  stack : Stack h c.base (c.addr::slots c.point)
  owner : FingerTree.Code.read h c.addr 2=some (.ptr node)

theorem Stack.transport {h k b xs} (s : Stack h b xs)
    (same : ∀ i∈b::xs,∀ f,FingerTree.Code.read k i f=FingerTree.Code.read h i f) : Stack k b xs :=
  ⟨s.down.copy (fun i hi => same i hi 5),s.up.copy (fun i hi => same i (.tail _ (List.mem_reverse.mp hi)) 4),
    fun i hi => (same i (.tail _ hi) 0).trans (s.bases i hi),s.unique⟩

structure BatchFrame (h k : Storage) (slots : Point→List ℕ) (xs : List Cell) : Prop where
  keys : k.keys=h.keys
  fields : ∀ i f,f≠2 → f≠4 → f≠5 → FingerTree.Code.read k i f=FingerTree.Code.read h i f
  owner : ∀ i,i∉xs.map Cell.addr → FingerTree.Code.read k i 2=FingerTree.Code.read h i 2
  outside : ∀ i,(∀ c∈xs,i∉region slots c) → ∀ f,FingerTree.Code.read k i f=FingerTree.Code.read h i f

def check : Code := .branch (.equal 4 5) (assign (.copy 3 8)) (assign (.copy 9 8))
def start : Code := .seq (ops [.assignment (.copy 0 4),.assignment (.copy 3 5),.assignment (.copy 0 7),.assignment (.clear 3)]) check
def own : Code := ops [.assignment (.copy 4 0),.write 4 2 9]
def forward : Code := .seq (ops [.read 4 1 4,.assignment (.clear 3)]) check
def visit : Routine 10 9 := .seq 0 (own.code 0) (.seq 0 (push.code 0) (forward.code 0))
def batchLoop : Routine 10 9 := .repeatWhile (.equal 8 9) 0 visit
def restore : Code := ops [.assignment (.copy 7 0),.assignment (.copy 5 3)]
def batch : Routine 10 9 := .seq 0 (start.code 0) (.seq 0 batchLoop (restore.code 0))

private def Cursor (m : Local) (a stop first retired : Word) (node : ℕ) :=
  m.reg 4=a ∧ m.reg 5=stop ∧ m.reg 6=retired ∧ m.reg 7=first ∧
  m.reg 8=(if a=stop then .nil else .ptr node) ∧ m.reg 9=.ptr node

private theorem check_exec (m : Local) (a stop : Word) (node : ℕ)
    (arg : m.reg 4=a) (guard_ : m.reg 5=stop) (z : m.reg 3=.nil) (root : m.reg 9=.ptr node) :
    check.exec m=some (m.put 8 (if a=stop then .nil else .ptr node)) := by
  by_cases e : a=stop <;> simp [check,Comparison.target,Script.exec,assign,Atom.exec,Assignment.eval,arg,guard_,z,root,e]

private theorem loop_runs (xs : List Cell) (m : Local) (slots : Point→List ℕ) (stop first retired : Word) (node : ℕ)
    (ind : Independent slots xs) (before : ∀ c∈xs,Before m.heap slots c)
    (thread : Links m.heap 1 (xs.map Cell.addr) stop) (away : ∀ c∈xs,Word.ptr c.addr≠stop)
    (cursor : Cursor m (nextAt (xs.map Cell.addr) stop) stop first retired node) :
    ∃ n,batchLoop.Runs m n (32*xs.length+1) m.size ∧ Cursor n stop stop first retired node ∧
      BatchFrame m.heap n.heap slots xs ∧ ∀ c∈xs,After n.heap slots node c := by
  induction xs generalizing m with
  | nil =>
    have ⟨a,b,_,_,mark,root⟩ := cursor
    have halt : (Comparison.equal 8 9).target m=some false := by simp [Comparison.target,mark,root,nextAt]
    exact ⟨m,(Routine.while_done (reg:=0) (body:=visit) halt).mono (by simp) le_rfl,cursor,⟨rfl,
      fun _ _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩,by simp⟩
  | cons c xs ih =>
    obtain ⟨at_,bound,ret,hd,test,root⟩ := cursor
    change m.reg 4=.ptr c.addr at at_
    have ne := away c List.mem_cons_self
    have go : (Comparison.equal 8 9).target m=some true := by simp [Comparison.target,test,root,nextAt,ne]
    have first_ := before c List.mem_cons_self
    obtain ⟨row,lk,point⟩ := fetch first_.base
    let u : Local := ⟨(m.put 0 (.ptr c.addr)).reg,m.heap.insert c.addr (Function.update row 2 (.ptr node))⟩
    have setOwner : own.exec m=some u := by
      simp [own,ops,Script.exec,Atom.exec,Assignment.eval,at_,root,lk,u,Store.put,Function.update]
    have fr : Preserves m.heap u.heap 2 := .edit lk ..
    have stack : Stack u.heap c.base (slots c.point) := ⟨first_.stack.down.copy (fun _ _ => fr.2 _ 5 (by decide)),
      first_.stack.up.copy (fun _ _ => fr.2 _ 4 (by decide)),fun i hi => (fr.2 i 0 (by decide)).trans (first_.stack.bases i hi),first_.stack.unique⟩
    obtain ⟨k,pushed,after_,keys,field,elsewhere,regs⟩ := push_runs u c.base c.addr _ stack first_.fresh
      (by simp [u,Store.put]) ((fr.2 _ 0 (by decide)).trans first_.base)
    have arm : BatchFrame m.heap k.heap slots [c] := by
      refine ⟨keys.trans fr.1.symm,fun i f n2 n4 n5 => (field i f n4 n5).trans (fr.2 i f n2),?owner,?_⟩
      case owner =>
        intro i bad
        have ne : i≠c.addr := by simpa using bad
        exact (field i 2 (by decide) (by decide)).trans (by simp [u,FingerTree.Code.read,Finmap.lookup_insert_of_ne,ne])
      intro i dis f
      have no := dis c List.mem_cons_self
      have dif : i≠c.addr ∧ i≠c.base ∧ i∉slots c.point := by simpa [region] using no
      exact (elsewhere i dif.1 dif.2.1 (fun h => dif.2.2 (List.mem_of_mem_head? h)) f).trans
        (by simp [u,FingerTree.Code.read,Finmap.lookup_insert_of_ne,dif.1])
    have done_ : After k.heap slots node c := ⟨after_,(field _ 2 (by decide) (by decide)).trans (by simp [u,FingerTree.Code.read])⟩
    have far := (List.pairwise_cons.mp ind).1
    have before' (e) (he : e∈xs) : Before k.heap slots e := by
      have untouched (i) (hi : i∈region slots e) (f) := arm.outside i (fun a ha => by
        obtain rfl : a=c := by simpa using ha
        exact fun bad => far e he bad hi) f
      have old := before e (.tail _ he)
      exact ⟨old.stack.transport (fun i yes => untouched i (.tail _ yes)),old.fresh,
        (untouched e.addr List.mem_cons_self 0).trans old.base⟩
    have next := (arm.fields c.addr 1 (by decide) (by decide) (by decide)).trans thread.1
    obtain ⟨br,bl,nxt⟩ := fetch next
    let word := nextAt (xs.map Cell.addr) stop
    let w := (k.put 4 word).put 3 .nil
    let z := w.put 8 (if word=stop then .nil else .ptr node)
    have high (j : Fin 10) (h : 4≤j.val) : k.reg j=m.reg j :=
      (regs j h).trans (by change (m.put 0 _).reg j=_;apply Function.update_of_ne;intro e;subst j;contradiction)
    have advance : forward.exec k=some z := by
      have clear := check_exec w word stop node (by simp [w,Store.put,Function.update])
        (by simpa [w,Store.put,Function.update,high 5 (by decide)] using bound)
        (by simp [w,Store.put]) (by simpa [w,Store.put,Function.update,high 9 (by decide)] using root)
      simp [forward,ops,Script.exec,Atom.exec,Assignment.eval,high 4 (by decide),at_,bl,nxt,w,word,z] at clear ⊢
      exact clear
    have cz : Cursor z word stop first retired node := ⟨by simp [z,w,Store.put,Function.update],
      (high 5 (by decide)).trans bound,(high 6 (by decide)).trans ret,(high 7 (by decide)).trans hd,
      by simp [z,Store.put],(high 9 (by decide)).trans root⟩
    obtain ⟨n,rest,out,tail,installed⟩ := ih z (List.pairwise_cons.mp ind).2 before'
      (thread.2.copy fun i _ => arm.fields i 1 (by decide) (by decide) (by decide)) (fun q h => away q (.tail _ h)) cz
    have visit_ := Routine.seq_runs 0 (own.sound 0 setOwner).1 (Routine.seq_runs 0 pushed (forward.sound 0 advance).1)
    have run := Routine.while_step go visit_ rest
    have sizeU : u.size=m.size := congrArg Finset.card fr.1.symm
    have sizeK : k.size=m.size := congrArg Finset.card arm.keys
    have sizeZ : z.size=m.size := sizeK
    refine ⟨n,run.mono ?_ ?_,out,⟨tail.keys.trans arm.keys,fun i f a b d => (tail.fields i f a b d).trans (arm.fields i f a b d),?owner,?_⟩,?_⟩
    case owner =>
      intro i outside
      have no : i≠c.addr ∧ i∉xs.map Cell.addr := by simpa using outside
      exact (tail.owner i no.2).trans (arm.owner i (by simpa using no.1))
    · change 4+1+(push.cost+1+forward.cost)+2+(32*xs.length+1)≤_
      rw [show push.cost=16 from rfl,show forward.cost=7 from rfl];simp;omega
    · simp [sizeU,sizeK,sizeZ]
    · intro i dis f
      exact (tail.outside i (fun q h => dis q (.tail _ h)) f).trans (arm.outside i (fun q h =>
        dis q (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))) f)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · have same (i) (hi : i∈region slots q) := tail.outside i (fun e he bad => far e he hi bad)
        exact ⟨done_.stack.transport (fun i hi => same i (by simpa [region,or_left_comm,or_comm,or_assoc] using hi)),
          (same q.addr List.mem_cons_self 2).trans done_.owner⟩
      · exact installed q hq

theorem batch_runs (m : Local) (xs : List Cell) (slots : Point→List ℕ) (stop : Word) (node : ℕ)
    (ind : Independent slots xs) (before : ∀ c∈xs,Before m.heap slots c)
    (chain : Links m.heap 1 (xs.map Cell.addr) stop) (away : ∀ c∈xs,Word.ptr c.addr≠stop)
    (arg : m.reg 0=nextAt (xs.map Cell.addr) stop) (guard_ : m.reg 3=stop) (root : m.reg 9=.ptr node) :
    ∃ n,batch.Runs m n (32*xs.length+18) m.size ∧ n.reg 0=m.reg 0 ∧ n.reg 3=stop ∧
      n.reg 6=m.reg 6 ∧ n.reg 9=.ptr node ∧ BatchFrame m.heap n.heap slots xs ∧ ∀ c∈xs,After n.heap slots node c := by
  let w := (((m.put 4 (m.reg 0)).put 5 stop).put 7 (m.reg 0)).put 3 .nil
  let u := w.put 8 (if m.reg 0=stop then .nil else .ptr node)
  have warm : start.exec m=some u := by
    have go := check_exec w (m.reg 0) stop node (by simp [w,Store.put,Function.update]) (by simp [w,Store.put,Function.update])
      (by simp [w,Store.put]) root
    simp [start,ops,Script.exec,Atom.exec,Assignment.eval,guard_,w,u,Store.put,Function.update] at go ⊢;exact go
  have cu : Cursor u (nextAt (xs.map Cell.addr) stop) stop (m.reg 0) (m.reg 6) node := by
    rw [←arg];exact ⟨by simp [u,w,Store.put,Function.update],by simp [u,w,Store.put,Function.update],rfl,
      by simp [u,w,Store.put,Function.update],by simp [u,Store.put],root⟩
  obtain ⟨k,loop_,c,frame,done_⟩ := loop_runs xs u slots stop (m.reg 0) (m.reg 6) node ind before chain away cu
  let n := (k.put 0 (m.reg 0)).put 3 stop
  have end_ : restore.exec k=some n := by simp [restore,ops,Script.exec,Atom.exec,Assignment.eval,c.2.2.2.1,c.2.1,n,Store.put,Function.update]
  have run := Routine.seq_runs 0 (start.sound 0 warm).1 (Routine.seq_runs 0 loop_ (restore.sound 0 end_).1)
  refine ⟨n,run.mono ?_ ?_,by simp [n,Store.put,Function.update],by simp [n,Store.put],c.2.2.1,c.2.2.2.2.2,frame,done_⟩
  · change 11+1+(32*xs.length+1+1+4)≤_;omega
  · change max m.size (max m.size k.size)≤_;simp [show k.size=m.size from congrArg Finset.card frame.keys]

end DCH.JoinDelete.Physical.LocatorStack

module

public import DCH.Parametric.HierarchyCarryMachine
import Mathlib.Tactic

/-! Bottom-up growth at arbitrary height. Physical parent links select
ordinary propagation or root publication. The logical witness records
the allocator's resident identifiers at each split. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyGrowMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (sibling)
open PageCollectMachine (Indexed items)
open HierarchyRepairMachine (Inputs entries)
open HierarchyReplaceMachine (Path Live)
open HierarchySeekMachine (Stack Held)
open HierarchyCarryMachine (addr packet)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 36 4
abbrev Code := Script 36 4
def mass {α : Type} : List (RecordKeys.Page.Frame α) → ℕ
  | [] => 0 | f::fs => (items (sibling f)).length+mass fs

private theorem closed_count {α : Type} (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α) :
    (items (RecordKeys.Page.close fs p).ret).length=(items p).length+mass fs := by
  induction fs generalizing p with
  | nil => simp [RecordKeys.Page.close,mass]
  | cons f fs ih =>
    cases f <;> simp only [RecordKeys.Page.close,RecordKeys.Page.Frame.enclose,ih,mass,sibling,
      RecordKeys.Page.link,items,List.length_append] <;> omega

private theorem entry_bound {α : Type} (f : RecordKeys.Page.Focus α) (z : Growth (RecordKeys.Item α)) :
    entries f z≤mass f.path+2 := by
  cases z with
  | one a => exact Nat.zero_le _
  | two a b =>
    simp only [entries,PageOverflowMachine.editedItems,PageCollectMachine.collect_items,List.append_nil,closed_count,
      RecordKeys.Page.link,items,List.length_append,List.length_cons,List.length_nil];omega

def levelTime {α : Type} (f : RecordKeys.Page.Focus α) := 120*f.path.length+776*(mass f.path+2)+566
def levelRows {α : Type} (f : RecordKeys.Page.Focus α) := 2*f.path.length+18*(mass f.path+2)+13

def work {k} : Path k → ℕ
  | .last _ f => levelTime f
  | .more _ f tail => levelTime f+work tail
def space {k} : Path k → ℕ
  | .last _ f => levelRows f
  | .more _ f tail => levelRows f+space tail

def Usable (h : Heap 4) (fs : List HierarchySeekMachine.Frame) :=
  ∀p∈fs,Live h (addr (p.height+1) p.tree) ∧
    ∀ j∈p.focus.path,Indexed (addr p.height) h (sibling j)

def Outside (old : ℕ) (p : HierarchySeekMachine.Frame) :=
  addr (p.height+1) p.tree≠old ∧ ∀ j∈p.focus.path,∀ e∈items (sibling j),addr p.height e.data≠old

def Separate {k} : Path k → Prop
  | .last .. => True
  | .more t _ rest => (∀p∈rest.frames,Outside t.1 p) ∧ Separate rest

/-- A successful run records the physical split name actually used at
every intermediate level and the two-child root publication, when needed. -/
inductive Outcome (g : ℕ) : {k : ℕ} → Path k → Growth (RecordKeys.Item (RecordKeys.Tree k)) → Heap 4 → Mem → Prop
  | last {k} {t : RecordKeys.Tree (k+1)} {f z h} {u : Mem} {sib grand}
      (root : u.reg 0=.ptr (PageRootMachine.rootId t.1 grand (t.2.repair g f z).ret))
      (rep : PageRootMachine.Published (addr k) u.heap t.1 sib grand (t.2.repair g f z).ret)
      (fresh : ∀ a b,(t.2.repair g f z).ret=.two a b → sib∉h.keys ∧ grand∉h.keys ∧ sib≠grand) :
      Outcome g (.last t f) z h u
  | more {k} {t : RecordKeys.Tree (k+1)} {f tail z h} {key : Option ℕ} {m u : Mem}
      (changed : PageResidentMachine.Effect h m.heap t.1)
      (fresh : ∀i,key=some i → i∉h.keys)
      (split : key.isSome=HierarchyPublishMachine.split (t.2.repair g f z).ret)
      (published : Inputs (addr (k+1)) m (packet t.1 key (t.2.repair g f z).ret))
      (rest : Outcome g tail (packet t.1 key (t.2.repair g f z).ret) m.heap u) :
      Outcome g (.more t f tail) z h u

def inspect : Code := ops [.read 32 3 28,.assignment (.clear 29)]
def finish : Code := ops [.assignment (.clear 30),.assignment (.constant 1 31)]
def again : Code := ops [.assignment (.clear 30),.assignment (.clear 31)]
def atRoot : Routine 36 4 := .seq 0 HierarchyRepairMachine.root (finish.code 0)
def atParent : Routine 36 4 := .seq 0 HierarchyCarryMachine.program (again.code 0)
def body : Routine 36 4 := .seq 0 (inspect.code 0) (.branch (.equal 28 29) atRoot atParent)
def loop := Routine.repeatWhile (.equal 30 31) 0 body
def program := Routine.seq 0 (again.code 0) loop

private theorem uncons {w f fs h} (st : Stack addr h w (f::fs)) :
    ∃ i v,w=.ptr i ∧ Held h i 3 v ∧ Stack addr h v fs := by
  cases st with | cons step _ tail => exact ⟨_,_,rfl,⟨_,step,rfl⟩,tail⟩

private theorem inspect_exec (s : Mem) {i v} (at_ : s.reg 32=.ptr i) (next : Held s.heap i 3 v) :
    inspect.exec s=some ((s.put 28 v).put 29 .nil) := by
  obtain ⟨r,rd,val⟩ := next
  simp [inspect,ops,Script.exec,Atom.exec,Assignment.eval,at_,rd,val]

private theorem tail_live {h w k} {path : Path k} (rep : Stack addr h w path.frames) : w≠.nil := by
  cases path with
  | last t f => obtain ⟨_,_,rfl,_,_⟩ := uncons rep;simp
  | more t f path => obtain ⟨_,_,rfl,_,_⟩ := uncons rep;simp

private theorem loop_runs (s : Mem) (g : ℕ) {k} (path : Path k) (z : Growth (RecordKeys.Item (RecordKeys.Tree k)))
    {w v c} (input : Inputs (addr k) s z) (frames : Stack addr s.heap w path.frames)
    (head : s.reg 32=w) (degree : s.reg 33=.scalar (g:ℝ)) (vp : s.reg 34=.ptr v) (cp : s.reg 35=.ptr c)
    (live : Usable s.heap path.frames) (unique : Separate path) (repeat_ : s.reg 30=s.reg 31) :
    ∃ u,loop.Runs s u (work path) (s.size+space path) ∧ Outcome g path z s.heap u ∧ u.size≤s.size+space path := by
  have enter : (Comparison.equal 30 31).target s=some true := by simp [Comparison.target,repeat_]
  induction path generalizing s w with
  | @last k t f =>
    obtain ⟨i,w,rfl,read,tail⟩ := uncons frames
    cases tail with | nil =>
      let a := (s.put 28 .nil).put 29 .nil
      have inspect_ := inspect.sound 0 (inspect_exec s head read)
      have at_ : (Comparison.equal 28 29).target a=some true := by simp [Comparison.target,a,Store.put,Function.update]
      obtain ⟨slot,sibs⟩ := live _ List.mem_cons_self
      obtain ⟨hd,_,lk,ty,_⟩ := slot.get
      have input_ : Inputs (addr k) a z := by cases z <;> exact input
      obtain ⟨m,sib,grand,edit,root,rep,fresh⟩ := HierarchyRepairMachine.root_runs addr a g ⟨k,t,f⟩ z input_ frames
        head degree sibs ⟨hd,lk,ty⟩ vp cp
      let u := (m.put 30 .nil).put 31 (.scalar 1)
      have mark : finish.exec m=some u := rfl
      have stop : (Comparison.equal 30 31).target u=some false := by simp [Comparison.target,u,Store.put,Function.update]
      have current := Routine.seq_runs 0 inspect_.1 (Routine.branch_runs (Q:=atParent) at_
        (Routine.seq_runs 0 edit (finish.sound 0 mark).1))
      have done_ := Routine.while_step enter current (Routine.while_done (reg:=0) (body:=body) stop)
      let d := f.path.length
      let n := entries f z
      have lim : n≤mass f.path+2 := entry_bound f z
      have sz : m.size≤s.size+2*d+18*n+13 := edit.output_size
      refine ⟨u,done_.mono ?_ ?_,.last root rep fresh,?_⟩
      · change 4+1+(120*d+776*n+544+1+4+1)+2+1≤120*d+776*(mass f.path+2)+566;omega
      · change max (max s.size (max s.size (max s.size (max (s.size+2*d+18*n+13) m.size)))) (max m.size m.size)≤s.size+(2*d+18*(mass f.path+2)+13)
        omega
      · change m.size≤s.size+(2*d+18*(mass f.path+2)+13);omega
  | @more k t f tail ih =>
    obtain ⟨i,next,rfl,read,rest⟩ := uncons frames
    let a := (s.put 28 next).put 29 .nil
    have inspect_ := inspect.sound 0 (inspect_exec s head read)
    have ne := tail_live rest
    have at_ : (Comparison.equal 28 29).target a=some false := by simp [Comparison.target,a,Store.put,Function.update,ne]
    obtain ⟨slot,sibs⟩ := live _ List.mem_cons_self
    have input_ : Inputs (addr k) a z := by cases z <;> exact input
    obtain ⟨m,key,w,edit,out,mw,stack,eff,sz,md,mv,mc,free,kind⟩ := HierarchyCarryMachine.carry_runs a g k t f z
      input_ frames head degree sibs slot vp cp
    let b := (m.put 30 .nil).put 31 .nil
    have mark : again.exec m=some b := rfl
    let packet_ := packet t.1 key (t.2.repair g f z).ret
    have child : Inputs (addr (k+1)) b packet_ := by
      change Inputs (addr (k+1)) m packet_ at out
      cases eq : packet_ <;> rw [eq] at out <;> exact out
    have usable : Usable b.heap tail.frames := by
      intro p hit
      obtain ⟨a_,others⟩ := unique.1 _ hit
      obtain ⟨held,safe⟩ := live p (List.mem_cons_of_mem _ hit)
      exact ⟨HierarchyCarryMachine.live_other eff a_ held,fun j hj => HierarchyCarryMachine.indexed_other eff (others j hj) (safe j hj)⟩
    obtain ⟨u,up,final,us⟩ := ih b packet_ child stack mw (md.trans degree) (mv.trans vp) (mc.trans cp) usable unique.2 rfl rfl
    have current := Routine.seq_runs 0 inspect_.1 (Routine.branch_runs (P:=atRoot) at_
      (Routine.seq_runs 0 edit (again.sound 0 mark).1))
    have full := Routine.while_step enter current up
    let d := f.path.length
    let n := entries f z
    have lim : n≤mass f.path+2 := entry_bound f z
    have sb : b.size≤s.size+2*d+18*n+8 := sz
    refine ⟨u,full.mono ?_ ?_,.more eff free kind child final,?_⟩
    · change 4+1+(120*d+776*n+392+1+4+1)+2+work tail≤120*d+776*(mass f.path+2)+566+work tail;omega
    · change max (max s.size (max s.size (max s.size (max (s.size+2*d+18*n+8) b.size)))) (max b.size (b.size+space tail))≤s.size+(2*d+18*(mass f.path+2)+13+space tail);omega
    · change u.size≤s.size+(2*d+18*(mass f.path+2)+13+space tail);omega

theorem Outcome.before {g k path z h m u} (earlier : PageEditMachine.Kept h m) (result : @Outcome g k path z m u) :
    Outcome g path z h u := by
  have present {j} (hit : j∈h.keys) : j∈m.keys := by
    cases rd : h.lookup j with
    | none => exact False.elim (Finmap.lookup_eq_none.mp rd (Finmap.mem_keys.mp hit))
    | some r => exact Finmap.mem_of_lookup_eq_some (earlier _ _ rd)
  cases result with
  | last root rep fresh =>
    exact .last root rep (fun a b split => ⟨fun hit => (fresh a b split).1 (present hit),
      fun hit => (fresh a b split).2.1 (present hit),(fresh a b split).2.2⟩)
  | more eff fresh split published rest =>
    exact .more (HierarchyCarryMachine.effect_before earlier eff) (fun i eq hit => fresh i eq (present hit)) split published rest

theorem Outcome.root {g k path z h u} (result : @Outcome g k path z h u) :
    ∃ i,u.reg 0=.ptr i ∧ Live u.heap i := by
  induction result with
  | @last k t f z h u sib grand root rep _ =>
    cases split_ : (t.2.repair g f z).ret with
    | one a => rw [split_] at root rep;exact ⟨t.1,root,HierarchyReplaceMachine.resident_live (parent:=id) rep⟩
    | two a b => rw [split_] at root rep;exact ⟨grand,root,HierarchyReplaceMachine.resident_live (parent:=id) rep.2.2⟩
  | more _ _ _ _ _ ih => exact ih

/-- Restore all ancestors from the actual saved stack. Consecutive
overflows may reach the root and raise its height. Physical resident
addresses serve as identifiers throughout the reconstructed hierarchy. -/
theorem grow_runs (s : Mem) (g : ℕ) {k} (path : Path k) (z : Growth (RecordKeys.Item (RecordKeys.Tree k)))
    {w v c} (input : Inputs (addr k) s z) (frames : Stack addr s.heap w path.frames)
    (head : s.reg 32=w) (degree : s.reg 33=.scalar (g:ℝ)) (vp : s.reg 34=.ptr v) (cp : s.reg 35=.ptr c)
    (live : Usable s.heap path.frames) (unique : Separate path) :
    ∃ u,program.Runs s u (4+1+work path) (s.size+space path) ∧ Outcome g path z s.heap u ∧
      u.size≤s.size+space path := by
  let m := (s.put 30 .nil).put 31 .nil
  have init : again.exec s=some m := rfl
  have ik : Inputs (addr k) m z := by cases z <;> exact input
  obtain ⟨u,run,out,size⟩ := loop_runs m g path z ik frames head degree vp cp live unique rfl
  have tr := Routine.seq_runs 0 (again.sound 0 init).1 run
  exact ⟨u,tr.mono le_rfl (by change max s.size (s.size+space path)≤_;omega),out,size⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyGrowMachine

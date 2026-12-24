module

public import DCH.Parametric.PagePackMachine
import Mathlib.Tactic

/-! A physical depth-first enumeration of the child entries of an edited
page. Each child resident supplies its tip descriptor through its extent
field. Right-before-left traversal produces the ordered stream by cons. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageCollectMachine
open BTree BTree.Addressed.DirectoryMachine PointerMachine Merger.Physical.BridgeCode PageEditMachine
open PagePackMachine (Forest)
open QueryPageMachine (directory fresh insert_fresh)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store (20+4) 4
abbrev Code := Script (20+4) 4

def items {α : Type} : RecordKeys.Page α → List (RecordKeys.Item α)
  | .tip e => [e]
  | .fork _ _ _ _ l r => items l ++ items r

theorem collect_items {α : Type} (p : RecordKeys.Page α) (tail : List (RecordKeys.Item α)) :
    (p.collect tail).ret=items p++tail := by
  induction p generalizing tail <;> simp_all [RecordKeys.Page.collect,items,List.append_assoc]

def Indexed {α : Type} (addr : α → ℕ) (h : Heap 4) (p : RecordKeys.Page α) := ∀ e∈items p,
  ∃ r i, h.lookup (addr e.data)=some r ∧ r 3=.ptr i ∧ Ref addr h (.tip e) i

theorem Indexed.mono {α} {addr : α → ℕ} {h k p} (idx : Indexed addr h p) (keep : Kept h k) : Indexed addr k p := by
  intro e mem
  obtain ⟨r,i,lk,ptr,ref⟩ := idx e mem
  exact ⟨r,i,keep _ _ lk,ptr,ref.mono keep⟩

def weight {α : Type} : RecordKeys.Page α → ℕ
  | .tip _ => 1
  | .fork _ _ _ _ l r => weight l+weight r+1

def total {α : Type} (ps : List (RecordKeys.Page α)) := (ps.map weight).sum
def order {α : Type} : List (RecordKeys.Page α) → List (RecordKeys.Item α)
  | [] => []
  | p::ps => order ps ++ items p

inductive Work {α : Type} (addr : α → ℕ) (h : Heap 4) : Word → List (RecordKeys.Page α) → Prop
  | nil : Work addr h .nil []
  | cons {p i head tail more} (lk : h.lookup head=some (PagePackMachine.listRow i tail))
      (tree : Stored (fun c => addr c.data) h (directory p) i) (indexed : Indexed addr h p)
      (rest : Work addr h tail more) : Work addr h (.ptr head) (p::more)

theorem Work.mono {α} {addr : α → ℕ} {h k w ps} (prior : Work addr h w ps) (keep : Kept h k) : Work addr k w ps := by
  induction prior with
  | nil => exact .nil
  | cons lk tree idx _ ih => exact .cons (keep _ _ lk) (tree.mono keep) (idx.mono keep) ih

def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def flag : Code := .branch (.equal 20 18) (set 19 1) (assign (.clear 19))
def Ready (s : Mem) (w a : Word) := s.reg 20=w ∧ s.reg 17=a ∧ s.reg 18=.nil ∧ s.reg 19=flagWord w

private theorem flag_exec (s : Mem) (nil_ : s.reg 18=.nil) :
    flag.exec s=some (s.put 19 (flagWord (s.reg 20))) := by
  by_cases eq : s.reg 20=.nil <;> simp [flag,flagWord,Script.exec,Comparison.target,
    Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,nil_,eq]

def enter : Code := ops [.read 20 0 0,.read 20 1 1,.read 0 0 3]
def emitTip : Code := ops [.read 0 2 0,.read 0 3 0,.assignment (.copy 1 20)]
def leaf : Routine (20+4) 4 := .seq 0 (emitTip.code 0) (.seq 0 (PagePackMachine.push.bank 4) (flag.code 0))
def leftFields : Fin 4 → Fin 16 := ![4,1,15,15]
def rightFields : Fin 4 → Fin 16 := ![5,2,15,15]
def children : Code := ops [.read 0 2 4,.read 0 3 5,.assignment (.clear 15)]
def resume_ : Code := .seq (assign (.copy 0 20)) flag
def fork : Routine (20+4) 4 := .seq 0 (children.code 0) (.seq 0 ((MakeRecord.make 2 leftFields).bank 8)
  (.seq 0 ((MakeRecord.make 0 rightFields).bank 8) (resume_.code 0)))
def body : Routine (20+4) 4 := .seq 0 (enter.code 0) (.branch (.equal 3 18) leaf fork)
def loop : Routine (20+4) 4 := .repeatWhile (.equal 19 18) 0 body

private def entered (s : Mem) (hd : ℕ) (next tag : Word) := ((s.put 0 (.ptr hd)).put 1 next).put 3 tag
private theorem enter_exec (s : Mem) {i hd next r} (w : s.reg 20=.ptr i)
    (lk : s.heap.lookup i=some (PagePackMachine.listRow hd next)) (cell : s.heap.lookup hd=some r) :
    enter.exec s=some (entered s hd next (r 0)) := by
  simp [enter,ops,Script.exec,Atom.exec,entered,Store.put,Function.update,w,lk,cell,PagePackMachine.listRow,row]

private theorem leaf_runs {α : Type} (addr : α → ℕ) (s : Mem) (e : RecordKeys.Item α)
    {hd a i next tail acc root} (ready : Ready s (.ptr hd) a)
    (lk : s.heap.lookup hd=some (PagePackMachine.listRow i next))
    (cell : s.heap.lookup i=some (row .nil .nil (.ptr (addr e.data)) .nil))
    (child : Indexed addr s.heap (.tip e)) (rest : Work addr s.heap next tail) (out : Forest addr s.heap a acc)
    (r : s.reg 16=root) :
    ∃ u b, body.Runs s u 50 (s.size+1) ∧ Ready u next b ∧ Work addr u.heap next tail ∧
      Forest addr u.heap b (.tip e::acc) ∧ Kept s.heap u.heap ∧ u.size=s.size+1 := by
  obtain ⟨hdr,d,read,ptr,ref⟩ := child e (by simp [items])
  let v := entered s i next .nil
  have init : enter.exec s=some v := enter_exec s ready.1 lk cell
  let t := ((v.put 0 (.ptr (addr e.data))).put 0 (.ptr d)).put 20 next
  have ev : emitTip.exec v=some t := by
    simp [emitTip,ops,Script.exec,Atom.exec,Assignment.eval,ptr,

      t,entered,v,row,Store.put,Function.update,cell,read]
  obtain ⟨m,b,push_,done_,stream,keep,sz⟩ := PagePackMachine.push_runs addr t.base rfl ref ready.2.1 out r ready.2.2.1
  let y := m.extend t.extra
  have run := PagePackMachine.push.bank_runs t.extra push_
  rw [Store.extend_base] at run
  let u := y.put 19 (flagWord next)
  have end_ : flag.exec y=some u := flag_exec y done_.2.2.1
  have sel : (Comparison.equal 3 18).target v=some true := by simp [Comparison.target,
    show v.reg 3=.nil from rfl,show v.reg 18=.nil from ready.2.2.1]
  have branch := Routine.branch_runs (Q:=fork) sel (Routine.seq_runs 0 (emitTip.sound 0 ev).1
    (Routine.seq_runs 0 run (flag.sound 0 end_).1))
  have trace := Routine.seq_runs 0 (enter.sound 0 init).1 branch
  have sy : y.size=s.size+1 := sz
  exact ⟨u,b,trace.mono (by decide) (by change max s.size (max s.size (max s.size (max (s.size+1) y.size)))≤_;omega),
    ⟨rfl,done_.2.1,done_.2.2.1,rfl⟩,rest.mono keep,stream,keep,sy⟩

private theorem fork_runs {α : Type} (addr : α → ℕ) (s : Mem)
    (l r : RecordKeys.Page α) {hd a i next tail acc x y n d}
    (ready : Ready s (.ptr hd) a) (lk : s.heap.lookup hd=some (PagePackMachine.listRow i next))
    (cell : s.heap.lookup i=some (row (.scalar n) (.scalar d) (.ptr x) (.ptr y)))
    (left : Stored (fun c => addr c.data) s.heap (directory l) x) (right : Stored (fun c => addr c.data) s.heap (directory r) y)
    (il : Indexed addr s.heap l) (ir : Indexed addr s.heap r)
    (rest : Work addr s.heap next tail) (accum : Forest addr s.heap a acc) :
    ∃ u b, body.Runs s u 50 (s.size+2) ∧ Ready u b a ∧ Work addr u.heap b (r::l::tail) ∧
      Forest addr u.heap a acc ∧ Kept s.heap u.heap ∧ u.size=s.size+2 := by
  let v := entered s i next (.scalar n)
  have init : enter.exec s=some v := enter_exec s ready.1 lk cell
  let t := ((v.put 4 (.ptr x)).put 5 (.ptr y)).put 15 .nil
  have ev : children.exec v=some t := by simp [children,ops,Script.exec,Atom.exec,Assignment.eval,
    t,v,entered,Store.put,Function.update,cell,row]
  let b := MakeRecord.made (t.base (K:=8)) 2 leftFields
  let c := b.extend (t.extra (K:=8))
  let g := MakeRecord.made (c.base (K:=8)) 0 rightFields
  let h := g.extend (c.extra (K:=8))
  let k := fresh t.heap
  let j := fresh c.heap
  have first := (MakeRecord.make 2 leftFields).bank_runs (t.extra (K:=8)) (MakeRecord.make_runs (t.base (K:=8)) 2 leftFields (by decide))
  have second := (MakeRecord.make 0 rightFields).bank_runs (c.extra (K:=8)) (MakeRecord.make_runs (c.base (K:=8)) 0 rightFields (by decide))
  rw [Store.extend_base] at first second
  have ldata : (t.base (K:=8)).reg ∘ leftFields=PagePackMachine.listRow x next := by funext j;fin_cases j <;> rfl
  have rdata : (c.base (K:=8)).reg ∘ rightFields=PagePackMachine.listRow y (.ptr k) := by funext j;fin_cases j <;> rfl
  have lc : c.heap.lookup k=some (PagePackMachine.listRow x next) := by
    change (t.heap.insert k ((t.base (K:=8)).reg ∘ leftFields)).lookup k=_
    rw [ldata];exact Finmap.lookup_insert _
  have rc : h.heap.lookup j=some (PagePackMachine.listRow y (.ptr k)) := by
    change (c.heap.insert j ((c.base (K:=8)).reg ∘ rightFields)).lookup j=_
    rw [rdata];exact Finmap.lookup_insert _
  have k₁ : Kept s.heap c.heap := (insert_fresh ..).1
  have k₂ : Kept c.heap h.heap := (insert_fresh ..).1
  have keep : Kept s.heap h.heap := fun a r lk => k₂ a r (k₁ a r lk)
  have cs : c.size=s.size+1 := (insert_fresh ..).2
  have hs : h.size=c.size+1 := (insert_fresh ..).2
  let u := (h.put 20 (.ptr j)).put 19 .nil
  have cp : (assign (.copy 0 20) : Code).exec h=some (h.put 20 (.ptr j)) := rfl
  have end_ : resume_.exec h=some u := by
    have flag_ := flag_exec (h.put 20 (.ptr j)) (show (h.put 20 (.ptr j)).reg 18=.nil from ready.2.2.1)
    simp only [resume_,Script.exec,cp,Option.bind_some]
    exact flag_
  have sel : (Comparison.equal 3 18).target v=some false := by simp [Comparison.target,
    show v.reg 3=.scalar n from rfl,show v.reg 18=.nil from ready.2.2.1]
  have branch := Routine.branch_runs (P:=leaf) sel (Routine.seq_runs 0 (children.sound 0 ev).1
    (Routine.seq_runs 0 first (Routine.seq_runs 0 second (resume_.sound 0 end_).1)))
  have trace := Routine.seq_runs 0 (enter.sound 0 init).1 branch
  refine ⟨u,.ptr j,trace.mono (by decide) ?_,⟨rfl,ready.2.1,ready.2.2.1,rfl⟩,
    .cons rc (right.mono keep) (ir.mono keep) (.cons (k₂ _ _ lc) (left.mono keep) (il.mono keep) (rest.mono keep)),
    accum.mono keep,keep,?_⟩
  · change max s.size (max s.size (max s.size (max (s.size+1) (max (c.size+1) h.size))))≤_;omega
  · change h.size=_;omega


private theorem sweep {α : Type} (addr : α → ℕ) (s : Mem) {tasks acc w a}
    (pending : Work addr s.heap w tasks) (out : Forest addr s.heap a acc) (ready : Ready s w a) :
    ∃ u b,loop.Runs s u (52*total tasks+1) (s.size+2*total tasks) ∧ u.reg 17=b ∧
      Forest addr u.heap b ((order tasks).map RecordKeys.Page.tip++acc) ∧
      Kept s.heap u.heap ∧ u.size≤s.size+2*total tasks := by
  generalize hv : total tasks=n
  induction n using Nat.strong_induction_on generalizing s tasks acc w a with
  | h n ih =>
    cases pending with
    | nil =>
      have test_ : (Comparison.equal 19 18).target s=some false := by simp [Comparison.target,ready.2.2.1,ready.2.2.2,flagWord]
      obtain rfl : n=0 := hv.symm
      exact ⟨s,a,(Routine.while_done (body:=body) (reg:=0) test_).mono (by decide) (by simp),
        ready.2.1,by simpa [order] using out,fun _ _ h => h,by simp⟩
    | @cons p i hd tail more cell stored indexed rest =>
      have yes : (Comparison.equal 19 18).target s=some true := by simp [Comparison.target,ready.2.2.1,ready.2.2.2,flagWord]
      cases p with
      | tip e =>
        cases stored with | tip rec_ =>
          have hn : n=total more+1 := by simpa [total,weight,Nat.add_comm] using hv.symm
          obtain ⟨v,b,one,done_,work_,accum,kv,size⟩ := leaf_runs addr s e ready cell rec_ indexed rest out rfl
          obtain ⟨u,j,run,top,forest,ku,su⟩ := ih (total more) (by omega) v work_ accum done_ rfl
          have trace := Routine.while_step yes one run
          exact ⟨u,j,trace.mono (by omega) (by omega),top,
            by simpa [order,items,List.append_assoc] using forest,fun a r hk => ku a r (kv a r hk),by omega⟩
      | fork lo hi a b l r =>
        cases stored with | fork cut value rd left right =>
          let next := r::l::more
          have hn : total next+1=n := by simpa [total,weight,next,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv
          have il : Indexed addr s.heap l := fun e he => indexed e (List.mem_append_left _ he)
          have ir : Indexed addr s.heap r := fun e he => indexed e (List.mem_append_right _ he)
          obtain ⟨v,d,one,state,list,accum,kv,sv⟩ := fork_runs addr s l r ready cell rd left right il ir rest out
          obtain ⟨u,j,run,top,forest,ku,su⟩ := ih (total next) (by omega) v list accum state rfl
          have trace := Routine.while_step yes one run
          exact ⟨u,j,trace.mono (by omega) (by omega),top,by simpa [order,items,List.append_assoc] using forest,
            fun a r hk => ku a r (kv a r hk),by omega⟩

def startFields : Fin 4 → Fin 16 := ![4,15,15,15]
def before : Code := ops [.read 0 2 4,.assignment (.clear 15),.assignment (.clear 17),.assignment (.clear 18)]
def begin_ : Routine (20+4) 4 := .seq 0 (before.code 0) (.seq 0 ((MakeRecord.make 0 startFields).bank 8) (resume_.code 0))
def program : Routine (20+4) 4 := .seq 0 begin_ loop

theorem collect_runs {α : Type} (addr : α → ℕ) (s : Mem) (p : RecordKeys.Page α) {i}
    (rep : Ref addr s.heap p i) (ptr : s.reg 0=.ptr i) (indexed : Indexed addr s.heap p) :
    ∃ u b, program.Runs s u (52*weight p+26) (s.size+2*weight p+1) ∧
      u.reg 17=b ∧ Forest addr u.heap b ((p.collect []).ret.map RecordKeys.Page.tip) ∧
      Kept s.heap u.heap ∧ u.size≤s.size+2*weight p+1 := by
  obtain ⟨lo,hi,r,read,_,_,stored⟩ := rep.read
  let m := (((s.put 4 (.ptr r)).put 15 .nil).put 17 .nil).put 18 .nil
  have pre : before.exec s=some m := by simp [before,ops,Script.exec,Atom.exec,Assignment.eval,m,ptr,read,descRow,row]
  let d := fresh m.heap
  let g := MakeRecord.made (m.base (K:=8)) 0 startFields
  let v := g.extend (m.extra (K:=8))
  have banked := (MakeRecord.make 0 startFields).bank_runs (m.extra (K:=8))
    (MakeRecord.make_runs (m.base (K:=8)) 0 startFields (by decide))
  rw [Store.extend_base] at banked
  have data : (m.base (K:=8)).reg ∘ startFields=PagePackMachine.listRow r .nil := by funext j;fin_cases j <;> rfl
  have lk : v.heap.lookup d=some (PagePackMachine.listRow r .nil) := by
    change (m.heap.insert d ((m.base (K:=8)).reg ∘ startFields)).lookup d=_
    rw [data];exact Finmap.lookup_insert _
  have keep : Kept s.heap v.heap := (insert_fresh ..).1
  have size : v.size=s.size+1 := (insert_fresh ..).2
  let z := (v.put 20 (.ptr d)).put 19 .nil
  have cp : (assign (.copy 0 20) : Code).exec v=some (v.put 20 (.ptr d)) := rfl
  have entered_ : resume_.exec v=some z := by
    simp only [resume_,Script.exec,cp,Option.bind_some]
    exact flag_exec _ rfl
  have init := Routine.seq_runs 0 (before.sound 0 pre).1 (Routine.seq_runs 0 banked (resume_.sound 0 entered_).1)
  have work : Work addr z.heap (.ptr d) [p] := .cons lk (stored.mono keep) (indexed.mono keep) .nil
  obtain ⟨u,b,run,top,out,ku,su⟩ := sweep addr z work .nil ⟨rfl,rfl,rfl,rfl⟩
  have trace := Routine.seq_runs 0 init run
  have sz : z.size=s.size+1 := size
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at trace su
  refine ⟨u,b,trace.mono ?_ ?_,top,?_,fun i r h => ku i r (keep i r h),by omega⟩
  · change 8+1+(10+1+4)+1+(52*weight p+1)≤_;omega
  · change max (max s.size (max (s.size+1) v.size)) (z.size+2*weight p)≤_;omega
  · simpa [order,collect_items] using out

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageCollectMachine

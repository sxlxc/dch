module

public import DCH.Parametric.PageKeyMachine
public import DCH.Parametric.PageRepairMachine
import Mathlib.Tactic

/-! Seek an edit location from the historical key and a reachable page
root. Each comparison follows real endpoint records, then records the
unvisited sibling so the ordinary page repair can ascend the physical zipper. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSeekMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref Frames)
open PageKeyMachine (Width Mem port CutAt)
open FingerTree.ReadCode.Block (Heap)
open FingerTree.Code.Flow
open scoped Classical

abbrev Small := PointerMachine.Store 32 4
abbrev Code := Script 32 4
def small (s : Mem) : Small := RegisterMap.gather (Fin.natAddEmb Width) s
def atPorts (p : Routine 32 4) := RegisterMap.program p (Fin.natAddEmb Width)

theorem ports_run {P : Routine 32 4} (s : Mem) {v time space}
    (run : P.Runs (small s) v time space) :
    ∃ u,(atPorts P).Runs s u time space ∧ small u=v := by
  let u := RegisterMap.store (Fin.natAddEmb Width) s.reg v
  have tr := RegisterMap.runs P (Fin.natAddEmb Width) s.reg run
  rw [show RegisterMap.store (Fin.natAddEmb Width) s.reg (small s)=s from RegisterMap.store_gather ..] at tr
  exact ⟨u,tr,RegisterMap.gather_store ..⟩

def nodeRow (cut : Word) (desc : ℕ) (left right : Word) := row cut (.ptr desc) left right

/-- The update view of a page shares its ordinary descriptor and carries
the historical separator and both child update links. Terminal records
also retain the child's stable resident address. -/
inductive Stored {α : Type} (addr slot : α → ℕ) (fb : Row) (tag : Point→ℕ) (h : Heap 4) :
    RecordKeys.Page α → ℕ → ℕ → Word → Prop
  | tip {e i d} (rd : h.lookup i=some (nodeRow .nil d (.ptr (addr e.data)) (.ptr (slot e.data))))
      (raw : CutAt h fb (slot e.data) (.key e.lo)) (valid : ∀z∈e.lo.origin,z.Valid tag)
      (ref : Ref addr h (.tip e) d) : Stored addr slot fb tag h (.tip e) i d .nil
  | fork {lo hi a b l r i d x j k ld rd lt rt} (cut : CutAt h fb x (.separator a b))
      (valid : ∀ z∈(Cut.separator a b).origin,z.Valid tag)
      (read : h.lookup i=some (nodeRow (.ptr x) d (.ptr j) (.ptr k)))
      (ref : Ref addr h (.fork lo hi a b l r) d)
      (left : Stored addr slot fb tag h l j ld lt) (right : Stored addr slot fb tag h r k rd rt) :
      Stored addr slot fb tag h (.fork lo hi a b l r) i d (.ptr x)

theorem Stored.mono {α : Type} {addr slot : α → ℕ} {fb tag h k p i d key}
    (ok : Stored addr slot fb tag h p i d key) (keep : Kept h k) : Stored addr slot fb tag k p i d key := by
  induction ok with
  | tip rd raw valid ref => exact .tip (keep _ _ rd) (raw.mono keep) valid (ref.mono keep)
  | fork cut valid read ref _ _ il ir => exact .fork (cut.mono keep) valid (keep _ _ read) (ref.mono keep) il ir

theorem Stored.get {α : Type} {addr slot : α → ℕ} {fb tag h p i d key} (ok : Stored addr slot fb tag h p i d key) :
    (∃ r,h.lookup i=some r ∧ r 0=key ∧ r 1=.ptr d) ∧ Ref addr h p d := by
  cases ok with
  | tip rd _ _ ref => exact ⟨⟨_,rd,rfl,rfl⟩,ref⟩
  | fork _ _ rd ref => exact ⟨⟨_,rd,rfl,rfl⟩,ref⟩

def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def mark : Code := .branch (.equal 1 11) (set 12 1) (assign (.clear 12))
def inspect : Code := .seq (load 4 0 1) mark
def begin_ : Code := .seq (ops [.assignment (.clear 11),.assignment (.constant 0 13),.assignment (.clear 5)]) inspect
def choose (left : Bool) : Code := ops [
  .read 4 (if left then 2 else 3) 8,.read 4 (if left then 3 else 2) 9,.read 9 1 9,
  .assignment (if left then .clear 10 else .constant 1 10)]
def route : Code := .branch (.less 2 13) (choose true) (choose false)
def fields : Fin 4 → Fin 16 := ![10,9,5,11]
def advance : Code := .seq (ops [.assignment (.copy 7 5),.assignment (.copy 8 4)]) inspect
def descend : Routine 32 4 := .seq 0 (route.code 0) (.seq 0 ((MakeRecord.make 7 fields).bank 16) (advance.code 0))
def body := Routine.seq (port 0) PageKeyMachine.program (atPorts descend)
def loop := Routine.repeatWhile (.equal (port 12) (port 11)) (port 0) body
def answer : Code := ops [.read 4 3 1,.read 4 2 0,.assignment (.copy 5 16)]
def program := Routine.seq (port 0) (atPorts (begin_.code 0)) (.seq (port 0) loop (atPorts (answer.code 0)))

def State (s : Small) (root arg : ℕ) (xs key : Word) :=
  s.reg 4=.ptr root ∧ s.reg 0=.ptr arg ∧ s.reg 5=xs ∧ s.reg 1=key ∧ s.reg 12=flagWord key ∧
  s.reg 11=.nil ∧ s.reg 13=.scalar 0

private theorem inspect_exec (s : Small) {i r} (ptr : s.reg 4=.ptr i) (lk : s.heap.lookup i=some r) (z : s.reg 11=.nil) :
    inspect.exec s=some ((s.put 1 (r 0)).put 12 (flagWord (r 0))) := by
  by_cases eq : r 0=.nil <;> simp [inspect,mark,load,Merger.Physical.BridgeCode.set,assign,flagWord,
    Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,Function.update,ptr,lk,z,eq]

private theorem descend_runs {α : Type} (s : Small) (f : RecordKeys.Page.Frame α)
    {i cut d j k dest sib next head arg} (left : Bool)
    (parent : s.heap.lookup i=some (nodeRow (.ptr cut) d (.ptr j) (.ptr k)))
    (sibling : ∃ r,s.heap.lookup (if left then k else j)=some r ∧ r 1=.ptr sib)
    (child : ∃ r,s.heap.lookup (if left then j else k)=some r ∧ r 0=next)
    (side : PageEditMachine.side f=if left then .nil else .scalar 1)
    (ready : State s i arg head (.ptr cut))
    (test : (Comparison.less 2 13).target s=some left)
    (ids : dest=if left then j else k) :
    ∃ u h,descend.Runs s u 40 (s.size+1) ∧ u.heap.lookup h=some (row (PageEditMachine.side f) (.ptr sib) head .nil) ∧
      State u dest arg (.ptr h) next ∧ Kept s.heap u.heap ∧ u.size=s.size+1 ∧
      ∀ j : Fin 32,16≤j.val → u.reg j=s.reg j := by
  obtain ⟨r,sr,sibD⟩ := sibling
  obtain ⟨c,cr,tag⟩ := child
  obtain ⟨rt,query,stack,_,_,z,zero⟩ := ready
  let alt := if left then k else j
  let v := (((s.put 8 (.ptr dest)).put 9 (.ptr alt)).put 9 (.ptr sib)).put 10 (PageEditMachine.side f)
  have ev : route.exec s=some v := by
    cases left <;> simp [route,Script.exec,test,choose,ops,Atom.exec,Assignment.eval,rt,parent,nodeRow,row,
      alt,v,side,ids,sr,sibD,Store.put,Function.update] at *
  let m := MakeRecord.made (v.base (K:=16)) 7 fields
  let b := m.extend (v.extra (K:=16) (R:=16))
  let h := QueryPageMachine.fresh s.heap
  have words : (v.base (K:=16)).reg ∘ fields=row (PageEditMachine.side f) (.ptr sib) head .nil := by
    funext j;fin_cases j <;> first | rfl | exact stack | exact z
  have bh : b.heap=s.heap.insert h (row (PageEditMachine.side f) (.ptr sib) head .nil) := congrArg (s.heap.insert h) words
  have keep : Kept s.heap b.heap := bh ▸ (QueryPageMachine.insert_fresh ..).1
  have live := keep _ _ cr
  let w := (b.put 5 (.ptr h)).put 4 (.ptr dest)
  let u := (w.put 1 next).put 12 (flagWord next)
  have advance_ : advance.exec b=some u := by
    have prev : (ops [.assignment (.copy 7 5),.assignment (.copy 8 4)] : Code).exec b=some w := rfl
    have finish := inspect_exec w rfl (ids ▸ live) z
    simpa only [advance,Script.exec,prev,Option.bind_some,tag] using finish
  have make_ := (MakeRecord.make 7 fields).bank_runs (v.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (v.base (K:=16)) 7 fields (by decide))
  rw [Store.extend_base] at make_
  have size : b.size=s.size+1 := (QueryPageMachine.insert_fresh s.heap ((v.base (K:=16)).reg ∘ fields)).2
  refine ⟨u,h,(Routine.seq_runs 0 (route.sound 0 ev).1 (Routine.seq_runs 0 make_ (advance.sound 0 advance_).1)).mono
    (by decide) (by change max s.size (max (s.size+1) b.size)≤_;omega),bh ▸ Finmap.lookup_insert _,
    ⟨rfl,query,rfl,rfl,rfl,z,zero⟩,keep,size,?_⟩
  intro j high
  fin_cases j <;> first | rfl | norm_num at high

def goLeft (x a b : Key) := decide ((test (.key x) (.separator a b)).ret=.lt)

def visits {α : Type} (x : Key) : RecordKeys.Page α → ℕ
  | .tip _ => 0
  | .fork _ _ a b l r => (if goLeft x a b then visits x l else visits x r)+1

private theorem state_after {s m : Mem} {i arg head key} (ready : State (small s) i arg head key)
    (ports : ∀j : Fin 32,j≠2 → m.reg (port j)=s.reg (port j)) : State (small m) i arg head key :=
  ⟨(ports 4 (by decide)).trans ready.1,(ports 0 (by decide)).trans ready.2.1,
    (ports 5 (by decide)).trans ready.2.2.1,(ports 1 (by decide)).trans ready.2.2.2.1,
    (ports 12 (by decide)).trans ready.2.2.2.2.1,(ports 11 (by decide)).trans ready.2.2.2.2.2.1,
    (ports 13 (by decide)).trans ready.2.2.2.2.2.2⟩

private theorem fork_runs {α : Type} (addr slot : α → ℕ) (s : Mem) (x a b : Key)
    {l r : RecordKeys.Page α} {fb tag i d arg key j k dl dr sl sr fs head}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (sep : CutAt s.heap fb key (.separator a b)) (sv : ∀z∈(Cut.separator a b).origin,z.Valid tag)
    (parent : s.heap.lookup i=some (nodeRow (.ptr key) d (.ptr j) (.ptr k)))
    (left : Stored addr slot fb tag s.heap l j dl sl) (right : Stored addr slot fb tag s.heap r k dr sr)
    (frames : Frames addr s.heap head fs) (ready : State (small s) i arg head (.ptr key)) :
    let side := goLeft x a b
    let frame := if side then RecordKeys.Page.Frame.left r else .right l
    ∃ m h,body.Runs s m (PageKeyMachine.clock+48) (s.size+1) ∧
      State (small m) (if side then j else k) arg (.ptr h) (if side then sl else sr) ∧
      Frames addr m.heap (.ptr h) (frame::fs) ∧ Kept s.heap m.heap ∧ m.size=s.size+1 ∧
      ∀ z : Fin 32,16≤z.val → m.reg (port z)=s.reg (port z) := by
  let left_ := goLeft x a b
  let f : RecordKeys.Page.Frame α := if left_ then .left r else .right l
  obtain ⟨m,cmp,stable,result,pass⟩ := PageKeyMachine.compare_runs s (.key x) (.separator a b) fb tag
    good valid sv input sep ready.2.1 ready.2.2.2.1
  have ms : m.size=s.size := congrArg (fun hp => hp.keys.card) stable
  have state := state_after ready pass
  have decide_ : (Comparison.less 2 13).target (small m)=some left_ := by
    change (small m).reg 2=_ at result
    simp only [Comparison.target,result,state.2.2.2.2.2.2]
    cases o : (test (.key x) (.separator a b)).ret <;> norm_num [left_,goLeft,o,Perturb.Sparse.Physical.encode]
  let sibling := if left_ then dr else dl
  have sib : ∃ w,m.heap.lookup (if left_ then k else j)=some w ∧ w 1=.ptr sibling := by
    rw [stable];cases h : left_ <;> simp [sibling,h]
    · obtain ⟨w,lk,_,d⟩ := left.get.1;exact ⟨w,lk,d⟩
    · obtain ⟨w,lk,_,d⟩ := right.get.1;exact ⟨w,lk,d⟩
  have ch : ∃ w,m.heap.lookup (if left_ then j else k)=some w ∧ w 0=(if left_ then sl else sr) := by
    rw [stable];cases h : left_ <;> simp
    · obtain ⟨w,lk,root,_⟩ := right.get.1;exact ⟨w,lk,root⟩
    · obtain ⟨w,lk,root,_⟩ := left.get.1;exact ⟨w,lk,root⟩
  have side : PageEditMachine.side f=if left_ then .nil else .scalar 1 := by cases h : left_ <;> simp [f,h,PageEditMachine.side]
  obtain ⟨z,h,step,rd,st,keep,sz,preserved⟩ := descend_runs (small m) f left_ (stable ▸ parent) sib ch side state decide_ rfl
  obtain ⟨u,run,out⟩ := ports_run m step
  have uh : u.heap=z.heap := congrArg PointerMachine.Store.heap out
  have us : u.size=z.size := congrArg PointerMachine.Store.size out
  have kept : Kept s.heap u.heap := uh ▸ stable ▸ keep
  have ref : Ref addr s.heap (PageEditMachine.sibling f) sibling := by
    cases h : left_ <;> simp [f,sibling,h,PageEditMachine.sibling]
    · exact left.get.2
    · exact right.get.2
  refine ⟨u,h,(Routine.seq_runs (port 0) cmp run).mono (by omega)
    (by change max s.size (m.size+1)≤_;omega),out ▸ st,
    Frames.cons (uh ▸ rd) (ref.mono kept) (frames.mono kept),kept,by change z.size=m.size+1 at sz;omega,?_⟩
  intro j high
  have ne : j≠2 := by intro e;have := congrArg Fin.val e;change j.val=2 at this;omega
  exact (congrArg (fun z : Small => z.reg j) out).trans ((preserved j high).trans (pass j ne))

private def Done {α : Type} (addr slot : α → ℕ) (s : Mem) (fb : Row) (tag : Point→ℕ) (site : RecordKeys.Page.Focus α) :=
  ∃ i w r,s.reg (port 4)=.ptr i ∧ s.reg (port 5)=w ∧ s.heap.lookup i=some r ∧
    r 2=.ptr (addr site.entry.data) ∧ r 3=.ptr (slot site.entry.data) ∧ CutAt s.heap fb (slot site.entry.data) (.key site.entry.lo) ∧
    (∀z∈site.entry.lo.origin,z.Valid tag) ∧ Frames addr s.heap w site.path

private theorem loop_runs {α : Type} (addr slot : α → ℕ) (x : Key) (p : RecordKeys.Page α)
    (s : Mem) {fb : Row} {tag : Point→ℕ} {i d arg key fs head}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (tree : Stored addr slot fb tag s.heap p i d key) (frames : Frames addr s.heap head fs)
    (ready : State (small s) i arg head key) :
    ∃ m,loop.Runs s m ((PageKeyMachine.clock+50)*visits x p+1) (s.size+visits x p) ∧
      Done addr slot m fb tag (p.seek x fs).ret.1 ∧ Kept s.heap m.heap ∧ m.size=s.size+visits x p ∧
      ∀ j : Fin 32,16≤j.val → m.reg (port j)=s.reg (port j) := by
  induction p generalizing s i d arg key fs head with
  | tip e =>
    cases tree with | tip read raw vv ref =>
      have no : (Comparison.equal (port 12) (port 11)).target s=some false := by
        simp [Comparison.target,show s.reg (port 12)=_ from ready.2.2.2.2.1,
          show s.reg (port 11)=_ from ready.2.2.2.2.2.1,flagWord]
      refine ⟨s,(Routine.while_done (reg:=port 0) (body:=body) no).mono (by simp [visits]) (by simp [visits]),
        ⟨i,head,_,ready.1,ready.2.2.1,read,rfl,rfl,raw,vv,frames⟩,fun _ _ h => h,by simp [visits],fun _ _ => rfl⟩
  | fork lo hi a b l r il ir =>
    cases tree with | @fork _ _ _ _ _ _ _ _ key j k dl dr sl sr cut sv rd ref left right =>
      obtain ⟨m,h,step,st,fr,keep,sz,reg⟩ := fork_runs addr slot s x a b good valid input cut sv rd left right frames ready
      have yes : (Comparison.equal (port 12) (port 11)).target s=some true := by
        simp [Comparison.target,show s.reg (port 12)=_ from ready.2.2.2.2.1,
          show s.reg (port 11)=_ from ready.2.2.2.2.2.1,flagWord]
      by_cases lt : (test (.key x) (.separator a b)).ret=.lt
      · simp only [goLeft,lt,decide_true,↓reduceIte] at st fr
        obtain ⟨u,run,done_,ku,us,pass⟩ := il m (input.mono keep) (left.mono keep) fr st
        have tr := Routine.while_step yes step run
        simp only [visits,goLeft,lt,decide_true,↓reduceIte,RecordKeys.Page.seek,Nat.mul_add,Nat.mul_one]
        exact ⟨u,tr.mono (by omega) (by omega),done_,fun i w lk => ku i w (keep i w lk),by omega,
          fun z high => (pass z high).trans (reg z high)⟩
      · simp only [goLeft,lt,decide_false,Bool.false_eq_true,↓reduceIte] at st fr
        obtain ⟨u,run,done_,ku,us,pass⟩ := ir m (input.mono keep) (right.mono keep) fr st
        have tr := Routine.while_step yes step run
        simp only [visits,goLeft,lt,decide_false,Bool.false_eq_true,↓reduceIte,RecordKeys.Page.seek,Nat.mul_add,Nat.mul_one]
        exact ⟨u,tr.mono (by omega) (by omega),done_,fun i w lk => ku i w (keep i w lk),by omega,
          fun z high => (pass z high).trans (reg z high)⟩

/-- Find the very child selected by the insertion algorithm and return the
physical sibling zipper, preserving the caller's update arguments. -/
theorem seek_runs {α : Type} (addr slot : α → ℕ) (s : Mem) (x : Key) (p : RecordKeys.Page α)
    {fb : Row} {tag : Point→ℕ} {i d arg key} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap p i d key)
    (root : s.reg (port 4)=.ptr i) (query : s.reg (port 0)=.ptr arg) :
    let site := (p.seek x []).ret.1
    ∃ u w,program.Runs s u ((PageKeyMachine.clock+50)*visits x p+26) (s.size+visits x p) ∧
      u.reg (port 0)=.ptr (addr site.entry.data) ∧ u.reg (port 1)=.ptr (slot site.entry.data) ∧
      CutAt u.heap fb (slot site.entry.data) (.key site.entry.lo) ∧ (∀ z ∈ site.entry.lo.origin, z.Valid tag) ∧
      u.reg (port 16)=w ∧ Frames addr u.heap w site.path ∧
      Kept s.heap u.heap ∧ u.size=s.size+visits x p ∧ ∀ j : Fin 32,17≤j.val → u.reg (port j)=s.reg (port j) := by
  obtain ⟨r,lk,tag_,_⟩ := tree.get.1
  let t := (((small s).put 11 .nil).put 13 (.scalar 0)).put 5 .nil
  let b := (t.put 1 key).put 12 (flagWord key)
  have init : begin_.exec (small s)=some b := by
    have zero : (ops [.assignment (.clear 11),.assignment (.constant 0 13),.assignment (.clear 5)] : Code).exec (small s)=some t := rfl
    have load_ := inspect_exec t root lk rfl
    simpa only [begin_,Script.exec,zero,Option.bind_some,tag_] using load_
  obtain ⟨u,init_,same⟩ := ports_run s (begin_.sound 0 init).1
  have uh : u.heap=s.heap := congrArg (fun z : Small => z.heap) same
  have us : u.size=s.size := congrArg (fun z : Small => z.size) same
  have ready : State (small u) i arg .nil key := same ▸ (show State b i arg .nil key from ⟨root,query,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨v,run,⟨j,w,row_,cursor,stack,read,child,rawptr,raw,vv,frames⟩,keep,vs,regs⟩ :=
    loop_runs addr slot x p u good valid (uh ▸ input) (uh ▸ tree) Frames.nil ready
  let site := (p.seek x []).ret.1
  let out := (((small v).put 1 (.ptr (slot site.entry.data))).put 0 (.ptr (addr site.entry.data))).put 16 w
  have ev : answer.exec (small v)=some out := by
    simp [answer,ops,Script.exec,Atom.exec,Assignment.eval,show (small v).reg 4=.ptr j from cursor,
      show (small v).heap.lookup j=some row_ from read,show (small v).reg 5=w from stack,child,rawptr,out,site,Store.put,Function.update]
  obtain ⟨m,fin,eq⟩ := ports_run v (answer.sound 0 ev).1
  have mh : m.heap=v.heap := congrArg (fun z : Small => z.heap) eq
  have ms : m.size=v.size := congrArg (fun z : Small => z.size) eq
  have get (z : Fin 32) : m.reg (port z)=out.reg z := congrArg (fun q : Small => q.reg z) eq
  have got (z : Fin 32) : u.reg (port z)=b.reg z := congrArg (fun q : Small => q.reg z) same
  have tr := Routine.seq_runs (port 0) init_ (Routine.seq_runs (port 0) run fin)
  refine ⟨m,w,tr.mono ?_ ?_,get 0,get 1,mh ▸ raw,vv,get 16,mh ▸ frames,mh ▸ uh ▸ keep,by omega,?_⟩
  · have a : begin_.cost≤14 := by decide
    have e : answer.cost≤6 := by decide
    omega
  · change max s.size (max (u.size+visits x p) v.size)≤_;omega
  · intro z high
    have ne {j : Fin 32} (bound : j.val<17) : z≠j := fun eq => (by have := congrArg Fin.val eq;omega)
    have vb : out.reg z=(small v).reg z := by simp [out,Store.put,Function.update_of_ne (ne (j:=1) (by decide)),Function.update_of_ne (ne (j:=0) (by decide)),Function.update_of_ne (ne (j:=16) (by decide))]
    have ub : b.reg z=(small s).reg z := by
      simp [b,t,Store.put,Function.update_of_ne (ne (j:=1) (by decide)),Function.update_of_ne (ne (j:=12) (by decide)),
        Function.update_of_ne (ne (j:=5) (by decide)),Function.update_of_ne (ne (j:=13) (by decide)),Function.update_of_ne (ne (j:=11) (by decide))]
    exact (get z).trans (vb.trans ((regs z (by omega)).trans ((got z).trans ub)))

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSeekMachine

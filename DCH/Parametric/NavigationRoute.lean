module

public import DCH.Parametric.NavigationCompare
public import DCH.Parametric.NavigationRepairFocus
import Mathlib.Tactic

/-! A nonallocating six-field search for the child being replaced.
The stored SoS separator selects each next physical navigation node.
The terminal yields the durable descriptor consumed by child splicing. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRoute
open PointerMachine Arena BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageKeyMachine (Width CutAt)
open PageSeekMachine (visits goLeft)
open Perturb.Sparse.Physical.Template Workspace RecordKeys.Physical
open scoped Classical

abbrev Mem := PointerMachine.Store (Width+47) 6
abbrev Code := Script (Width+47) 6
def port (r : Fin 47) : Fin (Width+47) := Fin.natAdd Width r
def native (j : Fin Width) : Fin (Width+47) := Fin.castAdd 47 j
def src (j : Fin 2) := native (Entry.src j)
def sign := native (Entry.work 2 1)
@[simp] theorem port_eq (i j : Fin 47) : port i=port j ↔ i=j := by
  constructor
  · intro h;have v := congrArg Fin.val h;change Width+i.val=Width+j.val at v;exact Fin.ext (by omega)
  · exact congrArg port
@[simp] theorem src_eq (i j : Fin 2) : src i=src j ↔ i=j := by
  constructor
  · intro h;have v := congrArg Fin.val h;change Entry.bank+i.val=Entry.bank+j.val at v;exact Fin.ext (by omega)
  · exact congrArg src
@[simp] theorem port_src (i : Fin 47) (j : Fin 2) : port i≠src j := by
  intro h;have v := congrArg Fin.val h;change Width+i.val=(Entry.src j).val at v
  have lt := (Entry.src (A:=2) j).isLt;change _<Width at lt;omega
@[simp] theorem src_port (i : Fin 2) (j : Fin 47) : src i≠port j := (port_src j i).symm

def flag : Code := .branch (.equal (src 1) (port 44)) (set (port 42) 0) (assign (.clear (port 42)))
def begin_ : Code := .seq (ops [.assignment (.copy (port 0) (src 0)),.read (port 45) 1 (port 37),
  .read (port 37) 3 (port 38),.read (port 38) 0 (port 39),.read (port 39) 0 (src 1),
  .assignment (.clear (port 44)),.assignment (.constant 0 (port 43))]) flag
def choose : Code := .branch (.less sign (port 43)) (load (port 39) 2 (port 39)) (load (port 39) 3 (port 39))
def jump : Code := .seq choose (.seq (load (port 39) 0 (src 1)) flag)
def body := Routine.seq (port 44) (NavigationCompare.cmp.bank 47) (jump.code (port 44))
def loop := Routine.repeatWhile (.equal (port 42) (port 44)) (port 44) body
def finish : Code := ops [.read (port 39) 2 (port 0),.read (port 0) 3 (port 0)]
def program := Routine.seq (port 44) (begin_.code (port 44)) (.seq (port 44) loop (finish.code (port 44)))

def marker (w : Word) : Word := if w=.nil then .scalar 0 else .nil
def Ready (s : Mem) (arg root : ℕ) (cut : Word) := s.reg (src 0)=.ptr arg ∧ s.reg (src 1)=cut ∧
  s.reg (port 39)=.ptr root ∧ s.reg (port 42)=marker cut ∧ s.reg (port 44)=.nil ∧ s.reg (port 43)=.scalar 0
def Saved (s t : Mem) := ∀j : Fin 47,j∈([1,2,40,45] : List (Fin 47)) → t.reg (port j)=s.reg (port j)

private theorem row {h : HeapFrame.Rows 6} {i r} (at_ : (Arena.project h).lookup i=some r) :
    ∃v,h.lookup i=some v ∧ Arena.dataFields (F:=4) v=r := by
  rw [Arena.project_lookup] at at_;cases eq : h.lookup i with
  | none => simp [eq] at at_
  | some v => exact ⟨v,rfl,by simpa [eq] using at_⟩

private theorem flag_exec (s : Mem) (w : Word) (tag : s.reg (src 1)=w) (zero : s.reg (port 44)=.nil) :
    flag.exec s=some (s.put (port 42) (marker w)) := by
  by_cases eq : w=.nil <;> simp [flag,marker,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,tag,zero,eq]

private theorem branch_runs (s : Mem) (arg i j k : ℕ) (key cut : Word) (left : Bool) {h d}
    (rd : s.heap.lookup i=some h) (shape : Arena.dataFields h=PageSeekMachine.nodeRow key d (.ptr j) (.ptr k))
    (cell : ∃v,s.heap.lookup (if left then j else k)=some v ∧ v 0=cut)
    (arg_ : s.reg (src 0)=.ptr arg) (pos : s.reg (port 39)=.ptr i) (zero : s.reg (port 44)=.nil) (threshold : s.reg (port 43)=.scalar 0)
    (cmp : (Comparison.less sign (port 43)).target s=some left) :
    ∃ t,jump.exec s=some t ∧ t.heap=s.heap ∧ Ready t arg (if left then j else k) cut ∧ Saved s t := by
  obtain ⟨v,read,edge⟩ := cell
  let next := if left then j else k
  let b := s.put (port 39) (.ptr next)
  let m := b.put (src 1) cut
  let t := m.put (port 42) (marker cut)
  have l : h 2=.ptr j := congrFun shape 2
  have r : h 3=.ptr k := congrFun shape 3
  have run : choose.exec s=some b := by
    cases left <;> simp [choose,Script.exec,cmp,load,Atom.exec,pos,rd,l,r,b,next]
  have set_ : (load (port 39) 0 (src 1) : Code).exec b=some m := by
    simp [load,Script.exec,Atom.exec,b,m,Store.put,Function.update,read,edge,next]
  have ev : jump.exec s=some t := by
    simp only [jump,Script.exec,run,Option.bind_some,set_];exact flag_exec m cut (Function.update_self ..) (by simpa [m,b,Store.put,Function.update] using zero)
  refine ⟨t,ev,rfl,?_,?_⟩
  · simp [Ready,t,m,b,Store.put,Function.update,arg_,zero,threshold,next]
  intro f mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> simp [t,m,b,Store.put,Function.update]

private theorem walk {α : Type} (addr slot : α→ℕ) (x : Key) (p : RecordKeys.Page α)
    (s : Mem) {fb : Row} {tag : Point→ℕ} {arg i d cut} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt (Arena.project s.heap) fb arg (.key x)) (tree : PageSeekMachine.Stored addr slot fb tag (Arena.project s.heap) p i d cut)
    (ready : Ready s arg i cut) (fs : List (RecordKeys.Page.Frame α)) :
    let e := (p.seek x fs).ret.1.entry
    ∃ t j h,loop.Runs s t ((NavigationCompare.clock+11)*visits x p+1) s.size ∧ t.heap=s.heap ∧
      t.reg (port 39)=.ptr j ∧ t.heap.lookup j=some h ∧ h 2=.ptr (addr e.data) ∧ Saved s t := by
  induction p generalizing s fs i d cut with
  | tip e =>
    cases tree with | tip read _ _ _ =>
      obtain ⟨v,rd,shape⟩ := row read
      have stop : (Comparison.equal (port 42) (port 44)).target s=some false := by simp [Comparison.target,ready.2.2.2.1,ready.2.2.2.2.1,marker]
      exact ⟨s,_,v,(Routine.while_done (reg:=port 44) (body:=body) stop).mono (by simp [visits]) le_rfl,rfl,ready.2.2.1,rd,congrFun shape 2,fun _ _ => rfl⟩
  | fork lo hi a b l r il ir =>
    cases tree with | @fork _ _ _ _ _ _ _ _ id j k _ _ lk rk cutoff ok read _ left right =>
      obtain ⟨z,compare_,heap,ext,answer⟩ := NavigationCompare.runs (s.base (K:=47)) (.key x) (.separator a b) fb tag good valid ok input cutoff ready.1 ready.2.1
      let m := z.extend (s.extra (R:=Width) (K:=47))
      have actual := NavigationCompare.cmp.bank_runs (s.extra (R:=Width) (K:=47)) compare_
      rw [Store.extend_base] at actual
      have mh : m.heap=s.heap := heap
      have copy (f : Fin 47) : m.reg (port f)=s.reg (port f) := by simp [m,port,PointerMachine.Store.extend,PointerMachine.Store.extra]
      have arg_ : m.reg (src 0)=.ptr arg := by
        simp only [m,src,native,Store.extend,Fin.addCases_left];exact (congrFun ext 0).trans ready.1
      let pick := goLeft x a b
      have test_ : (Comparison.less sign (port 43)).target m=some pick := by
        have order : m.reg sign=.scalar (Perturb.Sparse.Physical.encode (test (.key x) (.separator a b)).ret) := by simpa [m,sign,native,PointerMachine.Store.extend] using answer
        simp only [Comparison.target,order,copy,ready.2.2.2.2.2]
        cases eq : (test (.key x) (.separator a b)).ret <;> norm_num [pick,goLeft,eq,Perturb.Sparse.Physical.encode]
      obtain ⟨hr,rd,shape⟩ := row read
      have next : ∃v,m.heap.lookup (if pick then j else k)=some v ∧ v 0=(if pick then lk else rk) := by
        rw [mh]
        cases val : pick
        · obtain ⟨view,seen,tag_,_⟩ := right.get.1
          obtain ⟨v,hit,eq⟩ := row seen;exact ⟨v,hit,(congrFun eq 0).trans tag_⟩
        · obtain ⟨view,seen,tag_,_⟩ := left.get.1
          obtain ⟨v,hit,eq⟩ := row seen;exact ⟨v,hit,(congrFun eq 0).trans tag_⟩
      obtain ⟨q,jump_,qh,ready_,saved⟩ := branch_runs m arg _ j k _ _ pick (mh ▸ rd) shape next arg_
        ((copy 39).trans ready.2.2.1) ((copy 44).trans ready.2.2.2.2.1) ((copy 43).trans ready.2.2.2.2.2) test_
      have same := qh.trans mh
      have enter : (Comparison.equal (port 42) (port 44)).target s=some true := by simp [Comparison.target,ready.2.2.2.1,ready.2.2.2.2.1,marker]
      have step := Routine.seq_runs (port 44) actual (jump.sound (port 44) jump_).1
      have ms : m.size=s.size := congrArg (fun h : HeapFrame.Rows 6 => h.keys.card) mh
      have qs : q.size=s.size := congrArg (fun h : HeapFrame.Rows 6 => h.keys.card) same
      by_cases lt : (test (.key x) (.separator a b)).ret=.lt
      · have yes : pick=true := by simp [pick,goLeft,lt]
        simp only [yes,↓reduceIte] at ready_
        obtain ⟨u,j',h,tail,uh,pos,at_,out,pass⟩ := il q (same ▸ input) (same ▸ left) ready_ (.left r::fs)
        have full := Routine.while_step enter step tail
        refine ⟨u,j',h,full.mono ?_ ?_,uh.trans same,pos,at_,?_,fun f mem => (pass f mem).trans ((saved f mem).trans (copy f))⟩
        · simp only [visits,goLeft,lt,decide_true,↓reduceIte,Nat.mul_add,Nat.mul_one];rw [show jump.cost=7 from rfl];omega
        · change max (max s.size (max s.size m.size)) (max q.size q.size)≤s.size;omega
        · simpa [RecordKeys.Page.seek,lt] using out
      · have no : pick=false := by simp [pick,goLeft,lt]
        simp only [no,Bool.false_eq_true,↓reduceIte] at ready_
        obtain ⟨u,j',h,tail,uh,pos,at_,out,pass⟩ := ir q (same ▸ input) (same ▸ right) ready_ (.right l::fs)
        have full := Routine.while_step enter step tail
        refine ⟨u,j',h,full.mono ?_ ?_,uh.trans same,pos,at_,?_,fun f mem => (pass f mem).trans ((saved f mem).trans (copy f))⟩
        · simp only [visits,goLeft,lt,decide_false,Bool.false_eq_true,↓reduceIte,Nat.mul_add,Nat.mul_one];rw [show jump.cost=7 from rfl];omega
        · change max (max s.size (max s.size m.size)) (max q.size q.size)≤s.size;omega
        · simpa [RecordKeys.Page.seek,lt] using out

/-- Resolve the current historical index through the stable resident,
run every comparison on its stored raw cutoff and load the selected
child's durable parent descriptor. The search allocates no heap rows. -/
theorem route_runs {α : Type} (addr slot : α→ℕ) (x : Key) (st : RecordKeys.Store α) (s : Mem)
    {fb : Row} {tag : Point→ℕ} {arg resident base side lo hi result}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt (Arena.project s.heap) fb arg (.key x))
    (query : s.reg (port 0)=.ptr arg) (dest : s.reg (port 45)=.ptr resident)
    (page : HierarchySeekMachine.Held (Arena.project s.heap) resident 1 (.ptr base))
    (extent : HierarchySeekMachine.Held (Arena.project s.heap) base 3 (.ptr side))
    (nav : NavigationSidecar.At addr slot fb tag (Arena.project s.heap) st side lo hi)
    (child : HierarchySeekMachine.Held (Arena.project s.heap) (addr (st.dir.seek x []).ret.1.entry.data) 3 (.ptr result)) :
    ∃ t,program.Runs s t ((NavigationCompare.clock+11)*visits x st.dir+30) s.size ∧
      t.heap=s.heap ∧ t.reg (port 0)=.ptr result ∧ Saved s t := by
  obtain ⟨v,pr,pointer⟩ := page
  obtain ⟨p,rd,shape⟩ := row pr
  have toBase : p 1=.ptr base := (congrFun shape 1).trans pointer
  obtain ⟨v,hr,root⟩ := extent
  obtain ⟨h,hd,form⟩ := row hr
  have toSide : h 3=.ptr side := (congrFun form 3).trans root
  obtain ⟨i,d,cut,sr,stored,_,_,_,_,_⟩ := nav.get
  obtain ⟨data,sd,shape⟩ := row sr
  have toNav : data 0=.ptr i := congrFun shape 0
  obtain ⟨v,first,flag_,_⟩ := stored.get.1
  obtain ⟨f,fr,shape⟩ := row first
  have atCut : f 0=cut := (congrFun shape 0).trans flag_
  let b := ((((((s.put (src 0) (.ptr arg)).put (port 37) (.ptr base)).put (port 38) (.ptr side)).put
    (port 39) (.ptr i)).put (src 1) cut).put (port 44) .nil).put (port 43) (.scalar 0)
  let z := b.put (port 42) (marker cut)
  have initial : begin_.exec s=some z := by
    have main_ : (ops [.assignment (.copy (port 0) (src 0)),.read (port 45) 1 (port 37),.read (port 37) 3 (port 38),
      .read (port 38) 0 (port 39),.read (port 39) 0 (src 1),.assignment (.clear (port 44)),.assignment (.constant 0 (port 43))] : Code).exec s=some b := by
      simp [ops,Script.exec,Atom.exec,Assignment.eval,b,Store.put,Function.update,dest,query,rd,hd,toBase,toSide,sd,toNav,fr,atCut]
    simp only [begin_,Script.exec,main_,Option.bind_some]
    exact flag_exec b _ (by simp [b,Store.put,Function.update]) (by simp [b,Store.put,Function.update])
  have ready : Ready z arg i cut := by simp [Ready,z,b,Store.put,Function.update]
  obtain ⟨m,j,leaf,seek,mh,at_,entry,chosen,pass⟩ := walk addr slot x st.dir z good valid input stored ready []
  obtain ⟨c,cr,dp⟩ := child
  obtain ⟨chosenRow,des,eq⟩ := row cr
  have key : chosenRow 3=.ptr result := (congrFun eq 3).trans dp
  let t := (m.put (port 0) (.ptr (addr (st.dir.seek x []).ret.1.entry.data))).put (port 0) (.ptr result)
  have output : finish.exec m=some t := by
    simp [finish,ops,Script.exec,Atom.exec,Store.put,Function.update,at_,entry,chosen,t,show m.heap.lookup _=some chosenRow from mh ▸ des,key]
  have sz : m.size=s.size := congrArg (fun hp : HeapFrame.Rows 6 => hp.keys.card) mh
  have actual := Routine.seq_runs (port 44) (begin_.sound (port 44) initial).1 (Routine.seq_runs (port 44) seek (finish.sound (port 44) output).1)
  refine ⟨t,actual.mono ?_ ?_,mh,Function.update_self ..,?_⟩
  · change 17+1+((NavigationCompare.clock+11)*visits x st.dir+1+1+4)≤(NavigationCompare.clock+11)*visits x st.dir+30;omega
  · change max s.size (max s.size m.size)≤s.size;omega
  · intro k mem
    have old := pass k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simpa [b,z,t,Store.put,Function.update] using old


end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRoute

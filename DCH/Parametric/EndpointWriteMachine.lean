module

public import DCH.Parametric.PagePublicationMachine
import Mathlib.Tactic

/-! Construction of a cached endpoint from the historical source rows
retained by the addressed interval hierarchy. Crossing endpoints are
oriented and bounded by scalar instructions before page publication. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.EndpointWriteMachine
open PointerMachine Merger.Physical.BridgeCode BTree.Addressed.DirectoryMachine
open QueryPageMachine (endpoint bounded fresh insert_fresh)
open PageEditMachine (Ref Kept keyRow)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 16 4
abbrev Code := Script 16 4
def Raw (h : Heap 4) (i : ℕ) (p : Point) := ∃ r,h.lookup i=some r ∧ r 0=.scalar p.1 ∧ r 1=.scalar p.2

/-- A scalar-tagged descriptor is a permanent key. A descriptor tagged
with null retains both immutable line references used by a crossing. -/
inductive Input (h : Heap 4) : ℕ → Key → Prop
  | bottom {i r} (read : h.lookup i=some r) (kind : r 0=.scalar (-1)) : Input h i .bottom
  | zero {i r} (read : h.lookup i=some r) (kind : r 0=.scalar 0) : Input h i .zero
  | top {i r} (read : h.lookup i=some r) (kind : r 0=.scalar 1) : Input h i .top
  | edge {i a b r p q} (read : h.lookup i=some r) (kind : r 0=.nil)
      (left : r 1=.ptr a) (right : r 2=.ptr b) (ha : Raw h a p.point) (hb : Raw h b q.point) :
      Input h i (Key.edge p q)

theorem Input.mono {h k : Heap 4} {i x} (rep : Input h i x) (keep : Kept h k) : Input k i x := by
  cases rep with
  | bottom read kind => exact .bottom (keep _ _ read) kind
  | zero read kind => exact .zero (keep _ _ read) kind
  | top read kind => exact .top (keep _ _ read) kind
  | edge read kind left right ra rb =>
    obtain ⟨a,la,x,y⟩ := ra
    obtain ⟨b,lb,z,w⟩ := rb
    exact .edge (keep _ _ read) kind left right ⟨_,keep _ _ la,x,y⟩ ⟨_,keep _ _ lb,z,w⟩

def rawPoints : Code := ops [.read 0 1 3,.read 0 2 4,.read 3 0 5,.read 3 1 6,.read 4 0 7,.read 4 1 8]
def difference (x y z w : Fin 16) : Code := ops [
  .assignment (.arithmetic .sub w y 1),.assignment (.arithmetic .sub z x 2)]
def absolute : Code := .branch (.less 1 9) (assign (.arithmetic .sub 9 1 10)) (assign (.copy 1 10))
def bound : Code := .seq absolute (assign (.arithmetic .add 2 10 2))
def crossing : Code := .seq rawPoints (.branch (.less 5 7) (.seq (difference 5 6 7 8) bound)
  (.branch (.less 7 5) (.seq (difference 7 8 5 6) bound)
    (ops [.assignment (.constant 0 1),.assignment (.constant 1 2)])))
def inspect : Code := ops [.assignment (.clear 15),.assignment (.constant 0 9),.read 0 0 1]
def prepare : Code := .seq inspect (.branch (.equal 1 15) crossing (set 2 1))
def fields : Fin 4 → Fin 16 := ![1,2,15,15]
def program : Routine 16 4 := .seq 0 (prepare.code 0) (MakeRecord.make 0 fields)

private theorem bound_exec (s : Mem) (a : Ratio) (num : s.reg 1=.scalar a.num)
    (den : s.reg 2=.scalar a.den) (zero : s.reg 9=.scalar 0) (nil_ : s.reg 15=.nil) :
    ∃ u,bound.exec s=some u ∧ u.heap=s.heap ∧ u.reg 1=.scalar (bounded a).num ∧
      u.reg 2=.scalar (bounded a).den ∧ u.reg 15=.nil := by
  let w := s.put 10 (.scalar |a.num|)
  let u := w.put 2 (.scalar (a.den+|a.num|))
  have abs : absolute.exec s=some w := by
    by_cases neg : a.num<0
    · simp [absolute,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,Arithmetic.eval,
        num,zero,neg,w,abs_of_neg neg]
    · simp [absolute,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,num,zero,neg,w,
        abs_of_nonneg (le_of_not_gt neg)]
  have ev : (assign (.arithmetic .add 2 10 2) : Code).exec w=some u := by
    simp [assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,w,u,Store.put,Function.update,den]
  exact ⟨u,by simp [bound,Script.exec,abs,ev],rfl,num,rfl,nil_⟩

private theorem difference_exec (s : Mem) (x y z w : Fin 16) (p q : Point) (inc : p.1<q.1)
    (hx : s.reg x=.scalar p.1) (hy : s.reg y=.scalar p.2) (hz : s.reg z=.scalar q.1) (hw : s.reg w=.scalar q.2)
    (diff : x≠1 ∧ z≠1) (zero : s.reg 9=.scalar 0) (nil_ : s.reg 15=.nil) :
    ∃ u,(Script.seq (difference x y z w) bound).exec s=some u ∧ u.heap=s.heap ∧
      u.reg 1=.scalar (bounded (.contact p q inc)).num ∧ u.reg 2=.scalar (bounded (.contact p q inc)).den ∧ u.reg 15=.nil := by
  let m := (s.put 1 (.scalar (q.2-p.2))).put 2 (.scalar (q.1-p.1))
  have d : (difference x y z w).exec s=some m := by
    simp [difference,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,m,
      Function.update_of_ne,diff.1,diff.2,hx,hy,hz,hw]
  obtain ⟨u,ev,heap,n,den,e⟩ := bound_exec m (.contact p q inc) rfl rfl zero nil_
  exact ⟨u,by simp [Script.exec,d,ev],heap,n,den,e⟩

private theorem cross_exec (s : Mem) (p q : RecordKeys.Row) {i a b r}
    (ptr : s.reg 0=.ptr i) (lk : s.heap.lookup i=some r) (left : r 1=.ptr a) (right : r 2=.ptr b)
    (ra : Raw s.heap a p.point) (rb : Raw s.heap b q.point)
    (zero : s.reg 9=.scalar 0) (nil_ : s.reg 15=.nil) :
    ∃ u,crossing.exec s=some u ∧ u.heap=s.heap ∧ u.reg 1=.scalar (endpoint (Key.edge p q)).num ∧
      u.reg 2=.scalar (endpoint (Key.edge p q)).den ∧ u.reg 15=.nil := by
  obtain ⟨A,al,ax,ay⟩ := ra
  obtain ⟨B,bl,bx,by_⟩ := rb
  let m := (((((s.put 3 (.ptr a)).put 4 (.ptr b)).put 5 (.scalar p.point.1)).put 6 (.scalar p.point.2)).put
    7 (.scalar q.point.1)).put 8 (.scalar q.point.2)
  have raw : rawPoints.exec s=some m := by
    simp [rawPoints,ops,Script.exec,Atom.exec,Store.put,Function.update,m,ptr,lk,left,right,al,ax,ay,bl,bx,by_]
  have px : m.reg 5=.scalar p.point.1 := rfl
  have qx : m.reg 7=.scalar q.point.1 := rfl
  by_cases lt : p.point.1<q.point.1
  · obtain ⟨u,ev,heap,n,d,e⟩ := difference_exec m 5 6 7 8 p.point q.point lt rfl rfl rfl rfl (by decide) zero nil_
    refine ⟨u,?_,heap,?_,?_,e⟩
    · simpa [crossing,Script.exec,raw,Comparison.target,px,qx,lt] using ev
    · simpa [Key.edge,lt,endpoint] using n
    · simpa [Key.edge,lt,endpoint] using d
  · by_cases gt : q.point.1<p.point.1
    · obtain ⟨u,ev,heap,n,d,e⟩ := difference_exec m 7 8 5 6 q.point p.point gt rfl rfl rfl rfl (by decide) zero nil_
      refine ⟨u,?_,heap,?_,?_,e⟩
      · simpa [crossing,Script.exec,raw,Comparison.target,px,qx,lt,gt] using ev
      · simpa [Key.edge,lt,gt,endpoint] using n
      · simpa [Key.edge,lt,gt,endpoint] using d
    · let u := (m.put 1 (.scalar 0)).put 2 (.scalar 1)
      refine ⟨u,?_,rfl,?_,?_,nil_⟩
      · simp [crossing,Script.exec,raw,Comparison.target,px,qx,lt,gt,ops,Atom.exec,Assignment.eval,u]
      · simp [u,Store.put,Function.update,Key.edge,lt,gt,endpoint,Ratio.scalar]
      · simp [u,Store.put,Key.edge,lt,gt,endpoint,Ratio.scalar]

private theorem prepare_exec (s : Mem) {i x} (arg : Input s.heap i x) (handle : s.reg 0=.ptr i) :
    ∃ u,prepare.exec s=some u ∧ u.heap=s.heap ∧ u.reg 1=.scalar (endpoint x).num ∧
      u.reg 2=.scalar (endpoint x).den ∧ u.reg 15=.nil := by
  have pre (r) (lk : s.heap.lookup i=some r) :
      inspect.exec s=some (((s.put 15 .nil).put 9 (.scalar 0)).put 1 (r 0)) := by
    simp [inspect,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,handle,lk]
  have scalar_ (r) (key : Key) (q : ℝ) (lk : s.heap.lookup i=some r) (value : r 0=.scalar q)
      (keyValue : endpoint key=Ratio.scalar q) :
      ∃ u,prepare.exec s=some u ∧ u.heap=s.heap ∧ u.reg 1=.scalar (endpoint key).num ∧
        u.reg 2=.scalar (endpoint key).den ∧ u.reg 15=.nil := by
    let m := ((s.put 15 .nil).put 9 (.scalar 0)).put 1 (r 0)
    let u := m.put 2 (.scalar 1)
    refine ⟨u,?_,rfl,?_,?_,rfl⟩
    · simp [prepare,Script.exec,pre _ lk,Comparison.target,Store.put,Function.update,value,
        Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,m,u]
    · simp [u,m,Store.put,Function.update,value,keyValue,Ratio.scalar]
    · simp [u,Store.put,keyValue,Ratio.scalar]
  cases arg with
  | bottom read kind => exact scalar_ _ _ _ read kind rfl
  | zero read kind => exact scalar_ _ _ _ read kind rfl
  | top read kind => exact scalar_ _ _ _ read kind rfl
  | @edge a b r p q read kind left right ra rb =>
    let m := ((s.put 15 .nil).put 9 (.scalar 0)).put 1 (r 0)
    obtain ⟨u,ev,heap,n,d,nil_⟩ := cross_exec m p q handle read left right ra rb rfl rfl
    have eq : prepare.exec s=some u := by
      simp only [prepare,Script.exec,pre _ read,Option.bind_some]
      change ((Comparison.equal 1 15).target m).bind _=_
      simp [Comparison.target,show m.reg 1=.nil from kind,show m.reg 15=.nil from rfl]; exact ev
    exact ⟨u,eq,heap,n,d,nil_⟩

/-- Resolve either orientation of a crossing or a permanent endpoint,
allocate the two coordinate fields, and return their stable key handle.
Equal input abscissae implement the exact `Key.edge` zero case. -/
theorem program_runs (s : Mem) {i x} (arg : Input s.heap i x) (handle : s.reg 0=.ptr i) :
    ∃ u a, program.Runs s u 66 (s.size+1) ∧ u.reg 0=.ptr a ∧
      u.heap.lookup a=some (keyRow (endpoint x)) ∧ Kept s.heap u.heap ∧ u.size=s.size+1 := by
  obtain ⟨v,ev,heap,n,d,nil_⟩ := prepare_exec s arg handle
  let u := MakeRecord.made v 0 fields
  let a := fresh v.heap
  have data : v.reg ∘ fields=keyRow (endpoint x) := by
    funext j;fin_cases j <;> first | exact n | exact d | exact nil_
  have lk : u.heap.lookup a=some (keyRow (endpoint x)) := by
    change (v.heap.insert a (v.reg ∘ fields)).lookup a=_
    rw [data];exact Finmap.lookup_insert _
  have sz : v.size=s.size := congrArg (fun h => h.keys.card) heap
  have go := Routine.seq_runs 0 (prepare.sound 0 ev).1 (MakeRecord.make_runs v 0 fields (by decide))
  refine ⟨u,a,go.mono (by decide) (by rw [sz];omega),rfl,lk,?_,?_⟩
  · exact heap ▸ (insert_fresh ..).1
  · have h : u.size=v.size+1 := (insert_fresh ..).2
    omega


abbrev UpdateMem := PointerMachine.Store 24 4
abbrev UpdateCode := Script 24 4

def saveLow : UpdateCode := ops [.assignment (.copy 0 23),.assignment (.copy 22 0)]
def setFields : UpdateCode := ops [.assignment (.copy 23 2),.assignment (.copy 0 3),.assignment (.copy 21 4)]
def endpointPair : Routine 24 4 := .seq 0 (program.bank 8) (.seq 0 (saveLow.code 0)
  (.seq 0 (program.bank 8) (setFields.code 0)))
def update : Routine 24 4 := .seq 0 endpointPair (PagePublicationMachine.edit.bank 3)

/-- Resolve both historical keys, build the replacement page, then
publish it at the same outer address. The path comes from the original
symbolic edit focus. Cached real separators are generated by the code. -/
theorem update_runs {α : Type} (addr : α → ℕ) (s : UpdateMem) (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (e : RecordKeys.Item α) {lo hi w a hdr}
    (old : s.heap.lookup a=some hdr) (typed : PagePublicationMachine.Header hdr) (dest : s.reg 20=.ptr a)
    (low : Input s.heap lo e.lo) (high : Input s.heap hi e.hi)
    (l : s.reg 0=.ptr lo) (r : s.reg 22=.ptr hi) (child : s.reg 21=.ptr (addr e.data))
    (frames : PageEditMachine.Frames addr s.heap w focus.path) (cursor : s.reg 16=w) :
    ∃ u p, update.Runs s u (120*focus.path.length+185) (s.size+2*focus.path.length+4) ∧
      (st.repair g focus (.one e)).ret=.one ⟨st.arity,p⟩ ∧ u.reg 0=.ptr a ∧
      PagePublicationMachine.Published addr s.heap u.heap a hdr p ∧ u.size=s.size+2*focus.path.length+4 := by
  obtain ⟨m,i,first,ip,ik,km,sm⟩ := program_runs (s.base (K:=8)) low l
  let v := m.extend (s.extra (K:=8))
  have one := program.bank_runs (s.extra (K:=8)) first
  rw [Store.extend_base] at one
  let b := (v.put 23 (.ptr i)).put 0 (.ptr hi)
  have save : saveLow.exec v=some b := by
    simp [saveLow,ops,Script.exec,Atom.exec,Assignment.eval,b,Store.put,Function.update,
      show v.reg 0=.ptr i from ip,show v.reg 22=.ptr hi from r]
  obtain ⟨n,j,second,jp,jk,kn,sn⟩ := program_runs (b.base (K:=8)) (high.mono km) rfl
  let y := n.extend (b.extra (K:=8))
  have two := program.bank_runs (b.extra (K:=8)) second
  rw [Store.extend_base] at two
  let z := ((y.put 2 (.ptr i)).put 3 (.ptr j)).put 4 (.ptr (addr e.data))
  have args : setFields.exec y=some z := by
    simp [setFields,ops,Script.exec,Atom.exec,Assignment.eval,z,Store.put,Function.update,
      show y.reg 23=.ptr i from rfl,show y.reg 0=.ptr j from jp,show y.reg 21=.ptr (addr e.data) from child]
  have keep : Kept s.heap z.heap := fun i q lk => kn i q (km i q lk)
  have zs : z.size=s.size+2 := by change n.size=_; change n.size=m.size+1 at sn;change m.size=s.size+1 at sm;omega
  have bs : b.size=s.size+1 := sm
  have ys : y.size=s.size+2 := zs
  have found := Routine.seq_runs 0 one (Routine.seq_runs 0 (saveLow.sound 0 save).1
    (Routine.seq_runs 0 two (setFields.sound 0 args).1))
  have both : endpointPair.Runs s z 145 (s.size+2) := by
    apply found.mono (by decide)
    change max (s.size+1) (max b.size (max (b.size+1) y.size))≤_
    rw [bs,ys];omega
  obtain ⟨u,p,edit,result,root,out,sz⟩ := PagePublicationMachine.edit_runs addr (z.base (K:=3))
    g st focus e (keep _ _ old) typed dest (kn _ _ ik) jk rfl rfl rfl (frames.mono keep) cursor
  have er := PagePublicationMachine.edit.bank_runs (z.extra (K:=3)) edit
  rw [Store.extend_base] at er
  have trace := Routine.seq_runs 0 both er
  have size : u.size=s.size+2*focus.path.length+4 := by change u.size=z.size+_ at sz;omega
  refine ⟨u.extend (z.extra (K:=3)),p,trace.mono (by omega) ?_,result,root,
    ⟨out.page,fun a ne r lk => out.frame a ne r (keep _ _ lk),
      fun i S rep => out.vertical i S (rep.mono keep),fun i t rep => out.contact i t (rep.mono keep)⟩,size⟩
  change max (s.size+2) (z.size+2*(focus.path.length+1))≤_
  omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.EndpointWriteMachine

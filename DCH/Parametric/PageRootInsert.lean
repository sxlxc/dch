module

public import DCH.Parametric.PageRootMachine
public import DCH.Parametric.RecordExtent
import Mathlib.Tactic

/-! From a historical key at a one-level hierarchy to the published
post-insertion root. The single instruction table covers duplicates,
ordinary insertion, and the first increase in hierarchy height. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRootInsert
open PointerMachine BTree Merger.Physical.BridgeCode
open PageCollectMachine (Indexed)
open PageKeyMachine (Width CutAt)
open PageSeekMachine (small atPorts ports_run)
open PageRootMachine (Slot Published rootId)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store ((Width+32)+3) 4
abbrev Code := Script ((Width+32)+3) 4
def port (i : Fin 32) := Fin.castAdd 3 (PageKeyMachine.port i)
def extra (i : Fin 3) := Fin.natAdd (Width+32) i

def prepare : Code := ops [.assignment (.copy (extra 0) (port 20)),.assignment (.copy (extra 1) (port 30)),
  .assignment (.copy (extra 2) (port 31))]
def program := Routine.seq (port 0) (PageInsertMachine.program.bank 3)
  (.seq (port 0) (prepare.code (port 0)) ((atPorts PageRootMachine.grow).bank 3))

private theorem diff (i : Fin 3) (j : Fin 32) : extra i≠port j := by
  intro e;have bad := congrArg Fin.val e;change Width+32+i.val=Width+j.val at bad;omega

/-- The two spare resident headers are allocated by the program only in
the overflowing case, after search and repacking have finished. -/
theorem insert_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (g : ℕ) (st : RecordKeys.Store α) (e : RecordKeys.Item α)
    {fb : Row} {tag : Point→ℕ} {i d arg key old vertical contact}
    (good : fb.Valid tag) (valid : ∀z∈e.lo.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key e.lo))
    (tree : PageSeekMachine.Stored addr slot fb tag s.heap st.dir i d key)
    (root : s.reg (port 4)=.ptr i) (query : s.reg (port 0)=.ptr arg)
    (source : Indexed addr s.heap st.dir) (new_ : Indexed addr s.heap (.tip e))
    (fresh : s.reg (port 23)=.ptr (addr e.data)) (degree : s.reg (port 26)=.scalar (g : ℝ))
    (arity : s.reg (port 27)=.scalar (st.arity : ℝ)) (existing : Slot s.heap old)
    (target : s.reg (extra 0)=.ptr old) (vp : s.reg (extra 1)=.ptr vertical) (cp : s.reg (extra 2)=.ptr contact) :
    let f := (st.dir.seek e.lo []).ret.1
    let o := (test (.key e.lo) (.key f.entry.lo)).ret
    let n := PageInsertMachine.streamCount f e f.entry o
    let v := PageSeekMachine.visits e.lo st.dir
    let result := (st.repair g f (PageInsertMachine.insertChild e f.entry o)).ret
    ∃ u sibling grand,program.Runs s u ((PageKeyMachine.clock+50)*v+PageKeyMachine.clock+120*f.path.length+776*n+600)
      (s.size+v+2*f.path.length+18*n+13) ∧ u.reg (port 0)=.ptr (rootId old grand result) ∧
      Published addr u.heap old sibling grand result ∧ u.size≤s.size+v+2*f.path.length+18*n+13 ∧
      (∀ a b,result=.two a b → sibling∉s.heap.keys ∧ grand∉s.heap.keys ∧ sibling≠grand) := by
  let f := (st.dir.seek e.lo []).ret.1
  let o := (test (.key e.lo) (.key f.entry.lo)).ret
  let n := PageInsertMachine.streamCount f e f.entry o
  let v := PageSeekMachine.visits e.lo st.dir
  let result := (st.repair g f (PageInsertMachine.insertChild e f.entry o)).ret
  obtain ⟨m,edit_,packed,keep,sz⟩ := PageInsertMachine.insert_runs addr slot s.base g st e good valid input tree
    root query source new_ fresh degree arity
  let b := m.extend s.extra
  have editRun := PageInsertMachine.program.bank_runs s.extra edit_
  rw [Store.extend_base] at editRun
  have high (j : Fin 3) : b.reg (extra j)=s.reg (extra j) := by
    simp only [b,extra,Store.extend,Fin.addCases_right,Store.extra]
  let z := ((b.put (port 20) (.ptr old)).put (port 30) (.ptr vertical)).put (port 31) (.ptr contact)
  have prep : prepare.exec b=some z := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,z,Store.put,Function.update_of_ne (diff _ _),high,target,vp,cp]
  have low (j : Fin 32) (ne₁ : j≠20) (ne₂ : j≠30) (ne₃ : j≠31) : (small z.base).reg j=(small m).reg j := by
    have inj : Function.Injective port := (Fin.castAddEmb 3).injective.comp (Fin.natAddEmb Width).injective
    change z.reg (port j)=m.reg (PageKeyMachine.port j)
    simp only [z,Store.put,Function.update_of_ne (inj.ne ne₃),Function.update_of_ne (inj.ne ne₂),Function.update_of_ne (inj.ne ne₁)]
    simp only [b,port,Store.extend,Fin.addCases_left]
  have packed' : PageOverflowMachine.Packed addr ((small z.base).base (K:=2)) result := by
    change PageOverflowMachine.Packed addr ((small m).base (K:=2)) result at packed
    cases hh : result with
    | one a =>
      rw [hh] at packed
      obtain ⟨a,atRoot,rNil,tree⟩ := packed;exact ⟨a,(low 0 (by decide) (by decide) (by decide)).trans atRoot,
        (low 1 (by decide) (by decide) (by decide)).trans rNil,tree⟩
    | two a b =>
      rw [hh] at packed
      obtain ⟨a,b,x,y,ra,rb⟩ := packed
      exact ⟨a,b,(low 0 (by decide) (by decide) (by decide)).trans x,(low 1 (by decide) (by decide) (by decide)).trans y,ra,rb⟩
  have distinct {a b : Fin 32} (ne : a≠b) : port a≠port b :=
    ((Fin.castAddEmb 3).injective.comp (Fin.natAddEmb Width).injective).ne ne
  have p20 : (small z.base).reg 20=.ptr old := by
    change z.reg (port 20)=_;simp [z,Store.put,Function.update_of_ne (distinct (a:=20) (b:=31) (by decide)),Function.update_of_ne (distinct (a:=20) (b:=30) (by decide))]
  have p30 : (small z.base).reg 30=.ptr vertical := by
    change z.reg (port 30)=_;simp [z,Store.put,Function.update_of_ne (distinct (a:=30) (b:=31) (by decide))]
  have p31 : (small z.base).reg 31=.ptr contact := Function.update_self ..
  obtain ⟨u,si,gr,run,ptr,res,su,slots⟩ := PageRootMachine.grow_runs addr (small z.base) old result packed'
    (existing.mono keep) p20 p30 p31
  obtain ⟨q,call,eq⟩ := ports_run z.base run
  let fin := q.extend z.extra
  have publish := (atPorts PageRootMachine.grow).bank_runs z.extra call
  rw [Store.extend_base] at publish
  have tr := Routine.seq_runs (port 0) editRun (Routine.seq_runs (port 0) (prepare.sound (port 0) prep).1 publish)
  have sz' : b.size≤s.size+v+2*f.path.length+18*n+3 := sz
  have p : fin.reg (port 0)=.ptr (rootId old gr result) := by
    have get := (congrArg (fun v : PageSeekMachine.Small => v.reg 0) eq).trans ptr
    change q.reg (PageKeyMachine.port 0)=_ at get
    simpa only [fin,port,Store.extend,Fin.addCases_left] using get
  have heap : fin.heap=u.heap := congrArg (fun v : PageSeekMachine.Small => v.heap) eq
  have space : fin.size=u.size := congrArg (fun v : PageSeekMachine.Small => v.size) eq
  have count : u.size≤b.size+10 := by
    change u.size=b.size+PageRootMachine.growthRows result at su
    have := PageRootMachine.growthRows_le result;omega
  refine ⟨fin,si,gr,tr.mono ?_ ?_,p,heap ▸ res,?_,?_⟩
  · change (PageKeyMachine.clock+50)*v+PageKeyMachine.clock+120*f.path.length+776*n+300+1+(6+1+288)≤
      (PageKeyMachine.clock+50)*v+PageKeyMachine.clock+120*f.path.length+776*n+600
    omega
  · change max (s.size+v+2*f.path.length+18*n+3) (max b.size (b.size+10))≤s.size+v+2*f.path.length+18*n+13
    omega
  · change fin.size≤s.size+v+2*f.path.length+18*n+13;omega
  · intro a b split
    obtain ⟨nx,ny,ne⟩ := slots a b split
    have held {j} (hj : j∈s.heap.keys) : j∈(small z.base).heap.keys := by
      obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hj))
      exact Finmap.mem_of_lookup_eq_some (keep _ _ lk)
    exact ⟨fun h => nx (held h),fun h => ny (held h),ne⟩

def leafFocus (x : Key) (st : RecordKeys.Store (RecordKeys.Tree 0)) := (st.dir.seek x []).ret.1
def ordering (x : Key) (st : RecordKeys.Store (RecordKeys.Tree 0)) :=
  (test (.key x) (.key (leafFocus x st).entry.lo)).ret
def entryAt (x : Key) (serial : ℕ) : RecordKeys.Item (RecordKeys.Tree 0) := entry 0 (serial+1,x)
def repaired (g : ℕ) (x : Key) (serial : ℕ) (st : RecordKeys.Store (RecordKeys.Tree 0)) :=
  let f := leafFocus x st
  (st.repair g f (PageInsertMachine.insertChild (entryAt x serial) f.entry (ordering x st))).ret
def siblingName (x : Key) (serial : ℕ) (st : RecordKeys.Store (RecordKeys.Tree 0)) :=
  (initial x (leafFocus x st).entry.data (serial+1) (ordering x st)).batch.fresh

def resultRoot (old serial sib : ℕ) : Growth (RecordKeys.Store (RecordKeys.Tree 0)) → Root
  | .one p => .live 1 (old,p)
  | .two p q => .live 2 (RecordKeys.pair serial (old,p) (sib,q))

theorem put_root (g : ℕ) (x : Key) (old serial : ℕ) (ext : ℕ→Site) (st : RecordKeys.Store (RecordKeys.Tree 0))
    (canonical : ∀e∈PageCollectMachine.items st.dir,e=entry 0 e.data) :
    (put g x ⟨.live 1 (old,st),serial,ext⟩).ret.state.root =
      resultRoot old serial (siblingName x serial st) (repaired g x serial st) := by
  let f := leafFocus x st
  let o := ordering x st
  let z := initial x f.entry.data (serial+1) o
  have entry_ := canonical f.entry (PageInsertMachine.seek_items x st.dir []).1
  have low : f.entry.lo=f.entry.data.2 := congrArg RecordKeys.Item.lo entry_
  have key : (test (.key x) (.key f.entry.data.2)).ret=o := by change _=(test (.key x) (.key f.entry.lo)).ret;rw [low]
  have args : z.batch.result.map (entry 0)=PageInsertMachine.insertChild (entryAt x serial) f.entry o := by
    cases h : o <;> simp only [z,h,initial,PageInsertMachine.insertChild,Growth.map,entryAt,←entry_]
  let res := repaired g x serial st
  have done_ : (st.repair g f (z.batch.result.map (entry 0))).ret=res := congrArg (fun c => (st.repair g f c).ret) args
  have child : (growWrites g x old (serial+1) 0 f.entry.data).ret=z := by
    change initial x f.entry.data (serial+1) (test (.key x) (.key f.entry.data.2)).ret=z
    rw [key]
  have par : (growWrites g x serial (serial+1) 1 (old,st)).ret.batch=attach old serial z.batch res := by
    let childRun := (growWrites g x old (serial+1) 0 f.entry.data).ret
    change attach old serial childRun.batch (st.repair g f (childRun.batch.result.map (entry 0))).ret=_
    dsimp only [childRun]
    rw [child,done_]
  simp only [put,par]
  change _=resultRoot old serial z.batch.fresh res
  cases res <;> rfl

def LiveRoot (addr : RecordKeys.Tree 0→ℕ) (upper : ℕ→ℕ) (h : Heap 4) : Root → Prop
  | .live 1 t => PageResidentMachine.Resident addr id h (upper t.1) t.2.dir
  | .live 2 t => ∃ a b : RecordKeys.Tree 1,t=RecordKeys.pair t.1 a b ∧
      PageResidentMachine.Resident addr id h (upper a.1) a.2.dir ∧ PageResidentMachine.Resident addr id h (upper b.1) b.2.dir ∧
      PageResidentMachine.Resident id id h (upper t.1) (PageRootMachine.parentPage (upper a.1) (upper b.1) a.2 b.2)
  | _ => False

def rootAddress (upper : ℕ→ℕ) : Root → Word
  | .empty => .nil
  | .live 0 t => .ptr (upper t.1)
  | .live (_+1) t => .ptr (upper t.1)

private theorem sibling_fresh (x : Key) (s : ℕ) (t : RecordKeys.Store (RecordKeys.Tree 0)) :
    s<siblingName x s t := by
  unfold siblingName;cases ordering x t <;> simp [initial]

/-- For every canonical height-one input, the result is the live root
selected by the project's addressed insertion operation. Fresh logical
resident names are associated with the two real allocated addresses.
The old-name mapping stays valid for all earlier tickets. -/
theorem put_runs (addr slot : RecordKeys.Tree 0→ℕ) (names : ℕ→ℕ) (s : Mem) (g : ℕ)
    (x : Key) (old serial : ℕ) (ext : ℕ→Site) (st : RecordKeys.Store (RecordKeys.Tree 0))
    (older : old<serial) (canonical : ∀e∈PageCollectMachine.items st.dir,e=entry 0 e.data)
    {fb : Row} {tag : Point→ℕ} {i d arg key vertical contact}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (tree : PageSeekMachine.Stored addr slot fb tag s.heap st.dir i d key)
    (root : s.reg (port 4)=.ptr i) (query : s.reg (port 0)=.ptr arg)
    (source : Indexed addr s.heap st.dir) (new_ : Indexed addr s.heap (.tip (entryAt x serial)))
    (fresh : s.reg (port 23)=.ptr (addr (serial+1,x))) (degree : s.reg (port 26)=.scalar (g : ℝ))
    (arity : s.reg (port 27)=.scalar (st.arity : ℝ)) (existing : Slot s.heap (names old))
    (target : s.reg (extra 0)=.ptr (names old)) (vp : s.reg (extra 1)=.ptr vertical) (cp : s.reg (extra 2)=.ptr contact) :
    let out := (put g x ⟨.live 1 (old,st),serial,ext⟩).ret.state.root
    let f := leafFocus x st
    let n := PageInsertMachine.streamCount f (entryAt x serial) f.entry (ordering x st)
    let v := PageSeekMachine.visits x st.dir
    ∃ u next,program.Runs s u ((PageKeyMachine.clock+50)*v+PageKeyMachine.clock+120*f.path.length+776*n+600)
      (s.size+v+2*f.path.length+18*n+13) ∧ u.reg (port 0)=rootAddress next out ∧
      LiveRoot addr next u.heap out ∧ (∀ j<serial,next j=names j) ∧ u.size≤s.size+v+2*f.path.length+18*n+13 := by
  obtain ⟨u,si,gr,run,top,pages,bound,_⟩ := insert_runs addr slot s g st (entryAt x serial) good valid input tree root query
    source new_ fresh degree arity existing target vp cp
  change u.reg (port 0)=.ptr (rootId (names old) gr (repaired g x serial st)) at top
  change Published addr u.heap (names old) si gr (repaired g x serial st) at pages
  dsimp only
  rw [put_root g x old serial ext st canonical]
  let sib := siblingName x serial st
  have gt : serial<sib := sibling_fresh ..
  cases stage : repaired g x serial st with
  | one p =>
    rw [stage] at top pages
    exact ⟨u,names,run,top,pages,fun _ _ => rfl,bound⟩
  | two a b =>
    rw [stage] at top pages
    let next := Function.update (Function.update names sib si) serial gr
    have old_ {j} (jlt : j<serial) : next j=names j := by
      simp [next,Function.update_of_ne jlt.ne,Function.update_of_ne (jlt.trans gt).ne]
    have right : next sib=si := by simp [next,Function.update_of_ne gt.ne']
    have root_ : next serial=gr := by simp [next]
    refine ⟨u,next,run,?_,⟨(old,a),(sib,b),rfl,?_,?_,?_⟩,fun _ h => old_ h,bound⟩
    · change u.reg (port 0)=.ptr (next serial);rwa [root_]
    · change PageResidentMachine.Resident addr id u.heap (next old) a.dir;rw [old_ older];exact pages.1
    · change PageResidentMachine.Resident addr id u.heap (next sib) b.dir;rw [right];exact pages.2.1
    · change PageResidentMachine.Resident id id u.heap (next serial) (PageRootMachine.parentPage (next old) (next sib) a b)
      rw [root_,old_ older,right];exact pages.2.2

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRootInsert

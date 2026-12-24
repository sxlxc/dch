module

public import DCH.Parametric.PageSeekMachine
import Mathlib.Tactic

/-! Native insertion into one reachable level. The historical-key search
produces the actual edit zipper and resident handle. A second historical
comparison decides duplicate versus ordered child split. The resulting
repair runs against the physical rows at that location. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageInsertMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref Frames)
open PageCollectMachine (Indexed items)
open PageKeyMachine (Mem port CutAt)
open PageSeekMachine (Small small atPorts ports_run)
open PageOverflowMachine (Packed)
open FingerTree.Code.Flow
open scoped Classical

abbrev Code := Script 32 4

theorem seek_items {α : Type} (x : Key) (p : RecordKeys.Page α) (fs : List (RecordKeys.Page.Frame α)) :
    let f := (p.seek x fs).ret.1
    f.entry∈items p ∧ ∀ k∈f.path, k∈fs ∨ ∀ e∈items (PageEditMachine.sibling k),e∈items p := by
  induction p generalizing fs with
  | tip e => exact ⟨List.mem_cons_self,fun _ v => .inl v⟩
  | fork lo hi a b l r il ir =>
    by_cases lt : (test (.key x) (.separator a b)).ret=.lt
    · simp only [RecordKeys.Page.seek,lt,↓reduceIte,items]
      obtain ⟨hit,all_⟩ := il (.left r::fs)
      refine ⟨List.mem_append_left _ hit,?_⟩
      intro k mem;rcases all_ k mem with prior|sub
      · rcases List.mem_cons.mp prior with rfl|old
        · exact .inr (fun _ e => List.mem_append_right _ e)
        · exact .inl old
      · exact .inr (fun _ e => List.mem_append_left _ (sub _ e))
    · simp only [RecordKeys.Page.seek,lt,↓reduceIte,items]
      obtain ⟨hit,all_⟩ := ir (.right l::fs)
      refine ⟨List.mem_append_right _ hit,?_⟩
      intro k mem;rcases all_ k mem with prior|sub
      · rcases List.mem_cons.mp prior with rfl|old
        · exact .inr (fun _ e => List.mem_append_left _ e)
        · exact .inl old
      · exact .inr (fun _ e => List.mem_append_right _ (sub _ e))

def save : Code := assign (.copy 0 22)
def compareArgs : Code := ops [.assignment (.copy 0 24),.assignment (.copy 22 0)]
def decideArg : Code := assign (.constant 0 3)
def oldArg : Code := load 24 3 0
def clearRight : Code := assign (.clear 1)
def same : Routine 32 4 := .seq 0 (oldArg.code 0) (.seq 0 (PageEditMachine.close.bank 12) (clearRight.code 0))
def order (left : Bool) : Code := ops [.assignment (.copy (if left then 23 else 24) 0),
  .assignment (.copy (if left then 24 else 23) 1)]
def split : Routine 32 4 := .seq 0 ((Script.branch (.less 2 3) (order true) (order false)).code 0)
  (PageRepairMachine.two.bank 2)
def repair : Routine 32 4 := .seq 0 (decideArg.code 0) (.branch (.equal 2 3) same split)
def program := Routine.seq (port 0) (atPorts (save.code 0)) (.seq (port 0) PageSeekMachine.program
  (.seq (port 0) (atPorts (compareArgs.code 0)) (.seq (port 0) PageKeyMachine.program (atPorts repair))))

def insertChild {α : Type} (e old : RecordKeys.Item α) : Ordering → Growth (RecordKeys.Item α)
  | .lt => .two e old
  | .eq => .one old
  | .gt => .two old e

theorem replace_runs {α : Type} (addr : α → ℕ) (s : Small) (g : ℕ) (st : RecordKeys.Store α)
    (f : RecordKeys.Page.Focus α) (e : RecordKeys.Item α) {w} (old : Indexed addr s.heap (.tip e))
    (source : s.reg 24=.ptr (addr e.data)) (frames : Frames addr s.heap w f.path) (cursor : s.reg 16=w) :
    ∃ u,same.Runs s u (120*f.path.length+12) (s.size+2*f.path.length) ∧
      Packed addr (u.base (K:=2)) (st.repair g f (.one e)).ret ∧ Kept s.heap u.heap ∧ u.size=s.size+2*f.path.length := by
  obtain ⟨row_,i,lk,link,ref⟩ := old e List.mem_cons_self
  let t := s.put 0 (.ptr i)
  have prep : oldArg.exec s=some t := by simp [oldArg,load,Script.exec,Atom.exec,source,lk,link,t]
  obtain ⟨v,j,walk,ptr,built,kept,sz⟩ := PageEditMachine.close_runs addr (t.base (K:=12)) (.tip e) ref frames rfl cursor
  let m := v.extend (t.extra (K:=12) (R:=20))
  let u := m.put 1 .nil
  have go := PageEditMachine.close.bank_runs (t.extra (K:=12) (R:=20)) walk
  rw [Store.extend_base] at go
  have cp : clearRight.exec m=some u := rfl
  have tr := Routine.seq_runs 0 (oldArg.sound 0 prep).1 (Routine.seq_runs 0 go (clearRight.sound 0 cp).1)
  have ms : m.size=s.size+2*f.path.length := sz
  exact ⟨u,tr.mono (by change 1+1+(120*f.path.length+6+1+1)≤_;omega)
    (by change max s.size (max (s.size+2*f.path.length) m.size)≤_;omega),⟨j,ptr,rfl,built⟩,kept,ms⟩

def streamCount {α : Type} (f : RecordKeys.Page.Focus α) (e old : RecordKeys.Item α) : Ordering → ℕ
  | .lt => (PageOverflowMachine.editedItems f e old).length
  | .eq => 0
  | .gt => (PageOverflowMachine.editedItems f old e).length

private theorem repair_runs {α : Type} (addr : α → ℕ) (s : Small) (g : ℕ) (st : RecordKeys.Store α)
    (f : RecordKeys.Page.Focus α) (e : RecordKeys.Item α) (o : Ordering) {w}
    (new_ : Indexed addr s.heap (.tip e)) (old : Indexed addr s.heap (.tip f.entry))
    (fresh : s.reg 23=.ptr (addr e.data)) (source : s.reg 24=.ptr (addr f.entry.data))
    (val : s.reg 2=.scalar (Perturb.Sparse.Physical.encode o))
    (frames : Frames addr s.heap w f.path) (cursor : s.reg 16=w)
    (siblings : ∀k∈f.path,Indexed addr s.heap (PageEditMachine.sibling k))
    (degree : s.reg 26=.scalar (g : ℝ)) (arity : s.reg 27=.scalar (st.arity : ℝ)) :
    let n := streamCount f e f.entry o
    ∃ u,repair.Runs s u (120*f.path.length+776*n+246) (s.size+2*f.path.length+18*n+3) ∧
      Packed addr (u.base (K:=2)) (st.repair g f (insertChild e f.entry o)).ret ∧
      Kept s.heap u.heap ∧ u.size≤s.size+2*f.path.length+18*n+3 := by
  let t := s.put 3 (.scalar 0)
  have zero : decideArg.exec s=some t := rfl
  have empty : t.reg 3=.scalar 0 := rfl
  have order_ : t.reg 2=.scalar (Perturb.Sparse.Physical.encode o) := val
  have permute (left : Bool) (a b : RecordKeys.Item α)
      (perm : (order left).exec t=some ((t.put 0 (.ptr (addr a.data))).put 1 (.ptr (addr b.data))))
      (pos : (Comparison.less 2 3).target t=some left)
      (neq : (Comparison.equal 2 3).target t=some false)
      (ha : Indexed addr s.heap (.tip a)) (hb : Indexed addr s.heap (.tip b)) :
      let n := (PageOverflowMachine.editedItems f a b).length
      ∃ u,repair.Runs s u (120*f.path.length+776*n+246) (s.size+2*f.path.length+18*n+3) ∧
        Packed addr (u.base (K:=2)) (st.repair g f (.two a b)).ret ∧
        Kept s.heap u.heap ∧ u.size≤s.size+2*f.path.length+18*n+3 := by
    let z := (t.put 0 (.ptr (addr a.data))).put 1 (.ptr (addr b.data))
    have cp : (Script.branch (.less 2 3) (order true) (order false)).exec t=some z := by cases left <;> simp [Script.exec,pos,perm,z] at *
    obtain ⟨v,rep,packed,keep,sz⟩ := PageRepairMachine.two_runs addr (z.base (K:=2)) g st f a b rfl rfl ha hb frames cursor siblings degree arity
    let u := v.extend (z.extra (K:=2) (R:=30))
    have run := PageRepairMachine.two.bank_runs (z.extra (K:=2) (R:=30)) rep
    rw [Store.extend_base] at run
    have tr := Routine.seq_runs 0 (decideArg.sound 0 zero).1 (Routine.branch_runs (P:=same) neq
      (Routine.seq_runs 0 ((Script.branch (.less 2 3) (order true) (order false)).sound 0 cp).1 run))
    let n := (PageOverflowMachine.editedItems f a b).length
    refine ⟨u,tr.mono ?_ ?_,by simpa [u] using packed,keep,sz⟩
    · change 1+1+(5+1+(120*f.path.length+776*n+230)+1)≤_;omega
    · change max s.size (max s.size (max s.size (s.size+2*f.path.length+18*n+3)))≤_;omega
  cases o with
  | eq =>
    have yes : (Comparison.equal 2 3).target t=some true := by simp [Comparison.target,order_,empty,Perturb.Sparse.Physical.encode]
    obtain ⟨u,run,packed,keep,sz⟩ := replace_runs addr t g st f f.entry old source frames cursor
    have tr := Routine.seq_runs 0 (decideArg.sound 0 zero).1 (Routine.branch_runs (Q:=split) yes run)
    exact ⟨u,tr.mono (by change 1+1+(120*f.path.length+12+1)≤120*f.path.length+776*0+246;omega)
      (by change max s.size (max s.size (s.size+2*f.path.length))≤s.size+2*f.path.length+18*0+3;omega),
      packed,keep,by change u.size=s.size+2*f.path.length at sz;change _≤s.size+2*f.path.length+18*0+3;omega⟩
  | lt =>
    exact permute true e f.entry (by simp [order,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,Function.update,fresh,source])
      (by norm_num [Comparison.target,order_,empty,Perturb.Sparse.Physical.encode])
      (by norm_num [Comparison.target,order_,empty,Perturb.Sparse.Physical.encode]) new_ old
  | gt =>
    exact permute false f.entry e (by simp [order,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,Function.update,fresh,source])
      (by norm_num [Comparison.target,order_,empty,Perturb.Sparse.Physical.encode])
      (by norm_num [Comparison.target,order_,empty,Perturb.Sparse.Physical.encode]) old new_

/-- Insert at the child actually found from the page root. The code
performs both symbolic comparisons before choosing the one-child or
two-child repair, including balanced degree overflow. -/
theorem insert_runs {α : Type} (addr slot : α → ℕ) (s : Mem) (g : ℕ) (st : RecordKeys.Store α) (e : RecordKeys.Item α)
    {fb : Row} {tag : Point→ℕ} {i d arg key} (good : fb.Valid tag) (valid : ∀z∈e.lo.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key e.lo)) (tree : PageSeekMachine.Stored addr slot fb tag s.heap st.dir i d key)
    (root : s.reg (port 4)=.ptr i) (query : s.reg (port 0)=.ptr arg)
    (source : Indexed addr s.heap st.dir) (new_ : Indexed addr s.heap (.tip e))
    (fresh : s.reg (port 23)=.ptr (addr e.data))
    (degree : s.reg (port 26)=.scalar (g : ℝ)) (arity : s.reg (port 27)=.scalar (st.arity : ℝ)) :
    let f := (st.dir.seek e.lo []).ret.1
    let o := (test (.key e.lo) (.key f.entry.lo)).ret
    let n := streamCount f e f.entry o
    let v := PageSeekMachine.visits e.lo st.dir
    ∃ u,program.Runs s u ((PageKeyMachine.clock+50)*v+PageKeyMachine.clock+120*f.path.length+776*n+300)
      (s.size+v+2*f.path.length+18*n+3) ∧
      Packed addr ((small u).base (K:=2)) (st.repair g f (insertChild e f.entry o)).ret ∧
      Kept s.heap u.heap ∧ u.size≤s.size+v+2*f.path.length+18*n+3 := by
  let f := (st.dir.seek e.lo []).ret.1
  let o := (test (.key e.lo) (.key f.entry.lo)).ret
  let n := streamCount f e f.entry o
  let v := PageSeekMachine.visits e.lo st.dir
  let b := (small s).put 22 (.ptr arg)
  have cp : save.exec (small s)=some b := by simp [save,assign,Script.exec,Atom.exec,Assignment.eval,show (small s).reg 0=_ from query,b]
  obtain ⟨z,save_,zEq⟩ := ports_run s (save.sound 0 cp).1
  have zh : z.heap=s.heap := congrArg (fun z : Small => z.heap) zEq
  have zz : z.size=s.size := congrArg (fun z : Small => z.size) zEq
  have zReg (j : Fin 32) : z.reg (port j)=b.reg j := congrArg (fun t : Small => t.reg j) zEq
  obtain ⟨a,w,search_,atOld,atKey,oldCut,oldValid,stack,frames,ka,szA,pass⟩ := PageSeekMachine.seek_runs addr slot z e.lo st.dir
    good valid (zh ▸ input) (zh ▸ tree) ((zReg 4).trans root) ((zReg 0).trans query)
  have oldArg_ : a.reg (port 0)=.ptr (addr f.entry.data) := atOld
  have newArg : a.reg (port 22)=.ptr arg := (pass 22 (by decide)).trans (zReg 22)
  let t := ((small a).put 24 (.ptr (addr f.entry.data))).put 0 (.ptr arg)
  have prepared : compareArgs.exec (small a)=some t := by
    simp [compareArgs,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,Function.update,
      show (small a).reg 0=_ from oldArg_,show (small a).reg 22=_ from newArg]
  obtain ⟨m,prep_,mEq⟩ := ports_run a (compareArgs.sound 0 prepared).1
  have mh : m.heap=a.heap := congrArg (fun z : Small => z.heap) mEq
  have mz : m.size=a.size := congrArg (fun z : Small => z.size) mEq
  have mReg (j : Fin 32) : m.reg (port j)=t.reg j := congrArg (fun z : Small => z.reg j) mEq
  have held : Kept s.heap m.heap := mh ▸ zh ▸ ka
  obtain ⟨q,cmp_,qh,val,reg⟩ := PageKeyMachine.compare_runs m (.key e.lo) (.key f.entry.lo) fb tag good valid oldValid
    (input.mono held) (mh ▸ oldCut) (mReg 0) ((mReg 1).trans atKey)
  have qz : q.size=m.size := congrArg (fun he => he.keys.card) qh
  have kept : Kept s.heap q.heap := qh ▸ held
  have found := seek_items e.lo st.dir []
  have oldIdx : Indexed addr q.heap (.tip f.entry) := by
    intro x in_;obtain rfl : x=f.entry := by simpa [items] using in_
    exact (source.mono kept) _ found.1
  have siblings (k) (hk : k∈f.path) : Indexed addr q.heap (PageEditMachine.sibling k) := by
    have all_ := (found.2 k hk).resolve_left (by simp)
    exact fun x mem => (source.mono kept) x (all_ x mem)
  have frame : Frames addr q.heap w f.path := qh ▸ mh ▸ frames
  have arg23 : (small q).reg 23=.ptr (addr e.data) := (reg 23 (by decide)).trans ((mReg 23).trans
    ((pass 23 (by decide)).trans ((zReg 23).trans fresh)))
  have d26 : (small q).reg 26=.scalar (g : ℝ) := (reg 26 (by decide)).trans ((mReg 26).trans
    ((pass 26 (by decide)).trans ((zReg 26).trans degree)))
  have a27 : (small q).reg 27=.scalar (st.arity : ℝ) := (reg 27 (by decide)).trans ((mReg 27).trans
    ((pass 27 (by decide)).trans ((zReg 27).trans arity)))
  obtain ⟨u,edit_,packed,ku,su⟩ := repair_runs addr (small q) g st f e o (new_.mono kept) oldIdx arg23
    ((reg 24 (by decide)).trans (mReg 24)) val frame ((reg 16 (by decide)).trans ((mReg 16).trans stack)) siblings d26 a27
  obtain ⟨fin,final_,out⟩ := ports_run q edit_
  have fh : fin.heap=u.heap := congrArg (fun z : Small => z.heap) out
  have fs : fin.size=u.size := congrArg (fun z : Small => z.size) out
  have tr := Routine.seq_runs (port 0) save_ (Routine.seq_runs (port 0) search_ (Routine.seq_runs (port 0)
    prep_ (Routine.seq_runs (port 0) cmp_ final_)))
  change a.size=z.size+v at szA
  change u.size≤q.size+2*f.path.length+18*n+3 at su
  refine ⟨fin,tr.mono ?_ ?_,out ▸ packed,fun i r lk => fh ▸ ku _ _ (kept i r lk),by change fin.size≤s.size+v+2*f.path.length+18*n+3;omega⟩
  · change 1+1+((PageKeyMachine.clock+50)*v+26+1+(4+1+(PageKeyMachine.clock+7+1+(120*f.path.length+776*n+246))))≤(PageKeyMachine.clock+50)*v+PageKeyMachine.clock+120*f.path.length+776*n+300;omega
  · change max s.size (max (z.size+v) (max a.size (max m.size (q.size+2*f.path.length+18*n+3))))≤s.size+v+2*f.path.length+18*n+3;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageInsertMachine

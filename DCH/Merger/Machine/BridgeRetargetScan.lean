module

public import DCH.Merger.Machine.BridgeRetarget
public import DCH.Merger.Machine.BridgeEventIndex

/-! Recover a surviving partner by reading the original left/right
public handle fields of the old event rows. A fixed-size scan compares
the new homogeneous event column with both ends of every old arc and
returns its two public handles. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Retarget
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

structure Arc where
  row : ℕ
  left : Cell
  right : Cell

def Arc.edge (a : Arc) := (a.left.point,a.right.point)

structure Arc.Stored (a : Arc) (h : Storage) (rev : Bool) : Prop where
  left : read h a.row (EventIndex.rightField (!rev))=some (.ptr a.left.addr)
  right : read h a.row (EventIndex.rightField rev)=some (.ptr a.right.addr)
  lc : HasPayload h a.left
  rc : HasPayload h a.right

def scale (r dst : Reg) : Code := .seq (getX r dst) (assign (.arithmetic .mul dst 32 dst))
def bounds (rev : Bool) : Code := .seq (load 47 (EventIndex.rightField (!rev)) 28) <|
  .seq (load 47 (EventIndex.rightField rev) 29) (.seq (scale 28 31) (scale 29 33))
def accept : Code := .seq (assign (.copy 28 42)) (assign (.copy 29 43))
def test (tag : EventTag) : Code :=
  let rhs := if tag=.leftRay then .branch (.less 33 30) .skip accept else .branch (.less 30 33) accept .skip
  if tag=.rightRay then .branch (.less 30 31) .skip rhs else .branch (.less 31 30) rhs .skip

def select (rev : Bool) (tag : EventTag) := Script.seq (bounds rev) (test tag)
def selectSafe (i : Reg) := i∉[28,29,31,33,42,43]

private theorem scaled (s : Mem) (r dst : Reg) (ne : dst≠32) (c : Cell) (d : ℝ)
    (p : s.reg r=.ptr c.addr) (mem : HasPayload s.heap c) (den : s.reg 32=.scalar d) :
    (scale r dst).exec s=some (s.put dst (.scalar (c.point.1*d))) := by
  let t := (s.put dst (.ptr c.base)).put dst (.scalar c.point.1)
  have get : (getX r dst).exec s=some t := getX_exec mem p
  have keeps : t.reg 32=.scalar d := (Function.update_of_ne ne.symm _ _).trans ((Function.update_of_ne ne.symm _ _).trans den)
  have out : (assign (.arithmetic .mul dst 32 dst) : Code).exec t=some (t.put dst (.scalar (c.point.1*d))) := by
    simp [assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,keeps,show t.reg dst=.scalar c.point.1 from Function.update_self ..]
  rw [scale,Script.exec,get,Option.bind_some,out]
  simp only [t,put_twice]

theorem select_run (rev : Bool) (tag : EventTag) (a : Arc) (s : Mem) (x d : ℝ) (pos : 0<d)
    (num : s.reg 30=.scalar (x*d)) (den : s.reg 32=.scalar d) (ptr : s.reg 47=.ptr a.row) (stored : a.Stored s.heap rev) :
    ∃ t,(select rev tag).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 42=(if tag.InSpan a.left.point a.right.point x then .ptr a.left.addr else s.reg 42) ∧
      t.reg 43=(if tag.InSpan a.left.point a.right.point x then .ptr a.right.addr else s.reg 43) ∧
      ∀ k,selectSafe k → t.reg k=s.reg k := by
  let u := s.put 28 (.ptr a.left.addr)
  let v := u.put 29 (.ptr a.right.addr)
  let w := v.put 31 (.scalar (a.left.point.1*d))
  let n := w.put 33 (.scalar (a.right.point.1*d))
  have left_ : (load 47 (EventIndex.rightField (!rev)) 28 : Code).exec s=some u := read_exec ptr stored.left
  have right_ : (load 47 (EventIndex.rightField rev) 29 : Code).exec u=some v := read_exec ptr stored.right
  have xv : (scale 28 31).exec v=some w := scaled v _ _ (by decide) _ d rfl stored.lc den
  have yv : (scale 29 33).exec w=some n := scaled w _ _ (by decide) _ d rfl stored.rc den
  have pull : (bounds rev).exec s=some n := by simp only [bounds,Script.exec,left_,right_,xv,yv,Option.bind_some]
  let hit := (n.put 42 (.ptr a.left.addr)).put 43 (.ptr a.right.addr)
  have yes : accept.exec n=some hit := rfl
  have frame (k : Reg) (safe : selectSafe k) : n.reg k=s.reg k := by
    simp only [selectSafe,List.mem_cons,not_or] at safe;simp [n,w,v,u,Store.put,safe]
  have plain : (test tag).exec n=some (if tag.InSpan a.left.point a.right.point x then hit else n) := by
    have c₁ : (Comparison.less 30 31).target n=some (decide (x<a.left.point.1)) := by simp [Comparison.target,n,w,v,u,Store.put,num,pos]
    have c₂ : (Comparison.less 31 30).target n=some (decide (a.left.point.1<x)) := by simp [Comparison.target,n,w,v,u,Store.put,num,pos]
    have c₃ : (Comparison.less 30 33).target n=some (decide (x<a.right.point.1)) := by simp [Comparison.target,n,w,v,u,Store.put,num,pos]
    have c₄ : (Comparison.less 33 30).target n=some (decide (a.right.point.1<x)) := by simp [Comparison.target,n,w,v,u,Store.put,num,pos]
    cases tag <;> simp only [test,reduceCtorEq,ite_false,ite_true,Script.exec,c₁,c₂,c₃,c₄,Option.bind_some,yes,EventTag.InSpan,Set.mem_Ioo]
    all_goals split_ifs <;> simp_all <;> grind
  refine ⟨if tag.InSpan a.left.point a.right.point x then hit else n,by simp only [select,Script.exec,pull,Option.bind_some,plain],?_,?_,?_,?_⟩
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · intro k h;split
    · have e := h;simp only [selectSafe,List.mem_cons,not_or] at e
      exact (Function.update_of_ne e.2.2.2.2.2.1 _ _).trans ((Function.update_of_ne e.2.2.2.2.1 _ _).trans (frame k h))
    · exact frame k h

def scan (rev : Bool) (tag : EventTag) (link : Fin 9) : ℕ→Code
  | 0 => .skip
  | n+1 => .branch (.equal 47 5) .skip <|
    .seq (select rev tag) (.seq (load 47 link 47) (scan rev tag link n))

def readout (tag : EventTag) (x : ℝ) (rows : List Arc) (state : Word×Word) :=
  rows.foldl (fun held a => if tag.InSpan a.left.point a.right.point x then (.ptr a.left.addr,.ptr a.right.addr) else held) state

theorem scan_run (rev : Bool) (tag : EventTag) (link : Fin 9) (n : ℕ) (x d : ℝ) (pos : 0<d) (s : Mem) (rows : List Arc)
    (length_ : rows.length≤n) (ptr : s.reg 47=nextAt (rows.map Arc.row) .nil)
    (linked : Links s.heap link (rows.map Arc.row) .nil) (stored : ∀ a∈rows,a.Stored s.heap rev)
    (num : s.reg 30=.scalar (x*d)) (den : s.reg 32=.scalar d) (nil_ : s.reg 5=.nil) :
    ∃ t,(scan rev tag link n).exec s=some t ∧ t.heap=s.heap ∧
      (t.reg 42,t.reg 43)=readout tag x rows (s.reg 42,s.reg 43) ∧ ∀ k,k≠47 → selectSafe k → t.reg k=s.reg k := by
  induction n generalizing rows s with
  | zero =>
    obtain rfl : rows=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp length_)
    exact ⟨s,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    cases rows with
    | nil =>
      have end_ : (Comparison.equal 47 5).target s=some true := by simp [Comparison.target,ptr,nextAt,nil_]
      exact ⟨s,by simp [scan,Script.exec,end_],rfl,rfl,fun _ _ _ => rfl⟩
    | cons a rows =>
      have at_ : s.reg 47=.ptr a.row := ptr
      have more : (Comparison.equal 47 5).target s=some false := by simp [Comparison.target,at_,nil_]
      obtain ⟨t,choose,heap,a42,a43,keep⟩ := select_run rev tag a s x d pos num den at_ (stored a List.mem_cons_self)
      let u := t.put 47 (nextAt (rows.map Arc.row) .nil)
      have edge : (load 47 link 47 : Code).exec t=some u := read_exec ((keep 47 (by unfold selectSafe;decide)).trans at_) (heap ▸ linked.1)
      obtain ⟨v,tail_,end_,ports,regs⟩ := ih u rows (by simpa using length_) rfl (heap ▸ linked.2)
        (fun a m => heap ▸ stored a (.tail _ m)) ((keep 30 (by unfold selectSafe;decide)).trans num)
        ((keep 32 (by unfold selectSafe;decide)).trans den) ((keep 5 (by unfold selectSafe;decide)).trans nil_)
      refine ⟨v,by simp only [scan,Script.exec,more,Bool.false_eq_true,ite_false,choose,Option.bind_some,edge,tail_],
        end_.trans heap,?_,fun k ne safe => (regs k ne safe).trans ((Function.update_of_ne ne _ _).trans (keep k safe))⟩
      change (v.reg 42,v.reg 43)=readout tag x rows _
      rw [ports,show u.reg 42=t.reg 42 from rfl,show u.reg 43=t.reg 43 from rfl,a42,a43]
      by_cases good : tag.InSpan a.left.point a.right.point x <;> simp [good]

end DCH.Merger.Physical.BridgeCode.Retarget

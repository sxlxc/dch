module

public import DCH.Merger.Machine.BridgeRayCoordinates

/-! Reuse a stable ray equality row by comparing both exact homogeneous
coordinates. There are at most two prior rows of each polarity. When
both old rows miss, allocating the new equality takes one native step. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

structure RayRow where
  addr : ℕ
  point : Point

def RayRow.Stored (e : RayRow) (h : Storage) := ∃ v : Homogeneous,v.At e.point ∧
  read h e.addr 0=some (.scalar v.x) ∧ read h e.addr 1=some (.scalar v.y) ∧ read h e.addr 7=some (.scalar v.d)

def rowWord (e : Option RayRow) := (e.map (fun r => Word.ptr r.addr)).getD .nil

def candidate (p : Point) (e : Option RayRow) := e.filter fun r => r.point=p

def testCandidate (r : Reg) : Code := .branch (.equal r 5) .skip <|
  .seq (load r 7 10) <| .seq (load r 0 11) <| .seq (load r 1 12) <|
  .seq (assign (.arithmetic .mul 30 10 13)) <| .seq (assign (.arithmetic .mul 11 32 14)) <|
  .branch (.equal 13 14)
    (.seq (assign (.arithmetic .mul 31 10 13)) (.seq (assign (.arithmetic .mul 12 32 14))
      (.branch (.equal 13 14) (assign (.copy r 37)) .skip))) .skip

def valuesAt (s : Mem) (v : Homogeneous) := s.reg 30=.scalar v.x ∧ s.reg 31=.scalar v.y ∧ s.reg 32=.scalar v.d

theorem test_candidate (s : Mem) (r : Reg) (old : Option RayRow) (stored : ∀e∈old,e.Stored s.heap)
    (position : s.reg r=rowWord old) (away : r∉[10,11,12,13,14]) (nil_ : s.reg 5=.nil)
    (p : Point) (v : Homogeneous) (at_ : v.At p) (cur : valuesAt s v) :
    ∃t,(testCandidate r).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 37=(if (candidate p old).isSome then s.reg r else s.reg 37) ∧
      ∀k : Reg,k∉[10,11,12,13,14,37] → t.reg k=s.reg k := by
  cases old with
  | none => exact ⟨s,by simp [testCandidate,Script.exec,Comparison.target,position,rowWord,nil_],rfl,rfl,fun _ _ => rfl⟩
  | some e =>
    obtain ⟨w,ew,ox,oy,od⟩ := stored e rfl
    have has : s.reg r=.ptr e.addr := position
    simp only [List.mem_cons,not_or] at away
    let a := s.put 10 (.scalar w.d)
    let b := a.put 11 (.scalar w.x)
    let c := b.put 12 (.scalar w.y)
    let m := c.put 13 (.scalar (v.x*w.d))
    let n := m.put 14 (.scalar (w.x*v.d))
    let x := n.put 13 (.scalar (v.y*w.d))
    let y := x.put 14 (.scalar (w.y*v.d))
    have getD : (load r 7 10 : Code).exec s=some a := read_exec has od
    have getX : (load r 0 11 : Code).exec a=some b := read_exec ((Function.update_of_ne away.1 ..).trans has) ox
    have getY : (load r 1 12 : Code).exec b=some c := read_exec ((Function.update_of_ne away.2.1 ..).trans ((Function.update_of_ne away.1 ..).trans has)) oy
    have mulX : (assign (.arithmetic .mul 30 10 13) : Code).exec c=some m := by simp [assign,Script.exec,Atom.exec,Assignment.eval,c,b,a,Store.put,cur.1,m,Arithmetic.eval]
    have oldX : (assign (.arithmetic .mul 11 32 14) : Code).exec m=some n := by simp [assign,Script.exec,Atom.exec,Assignment.eval,m,c,b,a,Store.put,cur.2.2,n,Arithmetic.eval]
    have mulY : (assign (.arithmetic .mul 31 10 13) : Code).exec n=some x := by simp [assign,Script.exec,Atom.exec,Assignment.eval,n,m,c,b,a,Store.put,cur.2.1,x,Arithmetic.eval]
    have oldY : (assign (.arithmetic .mul 12 32 14) : Code).exec x=some y := by simp [assign,Script.exec,Atom.exec,Assignment.eval,x,n,m,c,b,a,Store.put,cur.2.2,y,Arithmetic.eval]
    have begin_ : (Comparison.equal r 5).target s=some false := by simp [Comparison.target,has,nil_]
    have matched : e.point=p ↔ v.x*w.d=w.x*v.d ∧ v.y*w.d=w.y*v.d := eq_comm.trans (Homogeneous.samePoint_iff at_ ew).symm
    have xx : (Comparison.equal 13 14).target n=some (decide (v.x*w.d=w.x*v.d)) := by simp [Comparison.target,n,m,Store.put]
    have yy : (Comparison.equal 13 14).target y=some (decide (v.y*w.d=w.y*v.d)) := by simp [Comparison.target,y,x,Store.put]
    have nr : y.reg r=s.reg r := by simp [y,x,n,m,c,b,a,Store.put,away]
    have frameN (k : Reg) (h : k∉[10,11,12,13,14]) : n.reg k=s.reg k := by simp only [List.mem_cons,not_or] at h;simp [n,m,c,b,a,Store.put,h]
    have frameY (k : Reg) (h : k∉[10,11,12,13,14]) : y.reg k=s.reg k := by simp only [List.mem_cons,not_or] at h;simp [y,x,n,m,c,b,a,Store.put,h]
    simp only [testCandidate,Script.exec,begin_,getD,getX,getY,mulX,oldX,xx,Option.bind_some,Bool.false_eq_true,ite_false]
    by_cases eqX : v.x*w.d=w.x*v.d
    · simp only [eqX,decide_true,ite_true,mulY,oldY,yy,Option.bind_some]
      by_cases eqY : v.y*w.d=w.y*v.d
      · refine ⟨y.put 37 (y.reg r),by simp [eqY,assign,Script.exec,Atom.exec,Assignment.eval],rfl,by simp [candidate,(matched.mpr ⟨eqX,eqY⟩),nr,Store.put],?_⟩
        intro k h;simp only [List.mem_cons,not_or] at h
        exact (Function.update_of_ne (by tauto : k≠37) ..).trans (frameY _ (by simp [h]))
      · have ne : e.point≠p := fun e => eqY (matched.mp e).2
        exact ⟨y,by simp [eqY],rfl,by simp [candidate,ne,frameY 37 (by decide)],fun k h => frameY k (by simp_all)⟩
    · have ne : e.point≠p := fun e => eqX (matched.mp e).1
      exact ⟨n,by simp [eqX],rfl,by simp [candidate,ne,frameN 37 (by decide)],fun k h => frameN k (by simp_all)⟩

end DCH.Merger.Physical.BridgeCode.RayScan

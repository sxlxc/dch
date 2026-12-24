module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Program
import Mathlib.Tactic

/-! Reuse the descriptor and its line for a new equality after the inward scan. The write leaves all high registers unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : State} {q : Exact.Query} {z : SiteData} {back : Bool}
  {l : Line} {h : Heap} {τ : Params} {S T U : Finset Point} {H : Finset Shortcut}
  {e : EdgeEquality S T H} {xs ys : List Loc}

def source (q : Exact.Query) (back : Bool) := if back then q.a else q.b
def line (q : Exact.Query) (l : Line) : Line := ⟨l.addr,q.c,q.d,none,none,none⟩
def bound (q : Exact.Query) (back : Bool) (l : Line) (d : BoundRec) : BoundRec :=
  ⟨d.addr,.equality,source q back,some (line q l)⟩
def update (z : SiteData) (back : Bool) (l : Line) (q : Exact.Query) :=
  if back then {z with hi := bound q back l z.hi} else {z with lo := bound q back l z.lo}
def write (h : Heap) (z : SiteData) (back : Bool) (l : Line) (q : Exact.Query) :=
  (h.insert l.addr (lineRow (line q l))).insert (boundary z back).addr
    (boundRow (bound q back l (boundary z back)))

theorem correct (res : Contact.Result h (!back) τ xs ys T e s q) (z : SiteData) (l : Line) :
    (boundary (update z back l q) back).matches τ back (.equality e) := by
  rw [show boundary (update z back l q) back = bound q back l (boundary z back) by cases back <;> rfl]
  exact ⟨rfl,by cases back; exact res.right;exact res.left,line q l,rfl,res.facing,res.along⟩

def code (back : Bool) : Step R_tp 10 := .seqList [
  .read (high 0) (if back then 3 else 2) (port 1), .read (port 1) 2 (port 2),
  .read (high 7) 6 (port 4), .clear (port 7), .const 0 (port 8),
  .write (port 2) 0 (high (if back then 9 else 8)),
  .write (port 2) 1 (high (if back then 8 else 9)),
  .write (port 2) 2 (port 7),.write (port 2) 3 (port 7),.write (port 2) 4 (port 7),
  .write (port 1) 0 (port 8),.write (port 1) 1 (high 7),
  .write (port 1) 3 (port 7),.write (port 1) 4 (port 4)]

def program (back : Bool) : Machine := (code back).toRoutine (port 27)

structure Rows (h : Heap) (z : SiteData) (back : Bool) (l : Line) : Prop where
  head : ∃ row, h.lookup z.addr = some row ∧ row (if back then 3 else 2) = .ptr (boundary z back).addr
  desc : ∃ stop, h.lookup (boundary z back).addr = some (boundRow (boundary z back) stop)
  link : (boundary z back).line = some l
  data : h.lookup l.addr = some (lineRow l)
  distinct : (boundary z back).addr ≠ l.addr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem program_runs (rows : Rows s.heap z back l) (cur : bankRegs s 0 = .ptr z.addr)
    (regs : At s (directed (!back) q))
    (cache : ∃ row, s.heap.lookup (source q back).cache = some row ∧
      row 6 = .ptr (source q back).addr) :
    ∃ t, (program back).Runs s t 27 s.size ∧ saved t = saved s ∧
      t.heap = write s.heap z back l q := by
  obtain ⟨⟨_,read,ptr⟩,⟨stop,d⟩,link,data,ne⟩ := rows
  obtain ⟨_,lk,addr⟩ := cache
  let j := boundary z back
  let v := source q back
  have key : boundRow j stop 2 = .ptr l.addr := by
    change DCH.Unified.JoinDelete.optPtr ((boundary z back).line.map Line.addr) = _
    rw [link];rfl
  have lr : Function.update (Function.update (Function.update (Function.update (Function.update
      (lineRow l) 0 (.ptr q.c.cache)) 1 (.ptr q.d.cache)) 2 .nil) 3 .nil) 4 .nil =
      lineRow (line q l) := by funext i;fin_cases i <;> rfl
  have br : Function.update (Function.update (Function.update (Function.update
      (boundRow j stop) 0 (.scalar 0)) 1 (.ptr v.cache)) 3 .nil) 4 (.ptr v.addr) =
      boundRow (bound q back l j) := by
    funext i;fin_cases i <;> first | rfl | exact key
  have b : bankRegs s 7 = .ptr v.cache := by cases back <;> exact regs.1.2.1
  have c : bankRegs s (if back then 9 else 8) = .ptr q.c.cache := by
    cases back;exact regs.1.2.2.1;exact regs.1.2.2.2
  have h : bankRegs s (if back then 8 else 9) = .ptr q.d.cache := by
    cases back;exact regs.1.2.2.2;exact regs.1.2.2.1
  let u := ((s.put (port 1) (.ptr j.addr)).put (port 2) (.ptr l.addr)).put (port 4) (.ptr v.addr)
  let t : State := ⟨((u.put (port 7) .nil).put (port 8) (.scalar 0)).reg,write s.heap z back l q⟩
  simp only [bankRegs,Fusion.reg_saved] at cur b c h
  dsimp only [j,v] at key br b
  have ev : (code back).exec s = some t := by
    simp +decide
      [apart,code,Step.seqList,Step.exec,Store.put,high,cur,read,ptr,d,key,b,lk,addr,
        c,h,data,lr,Finmap.lookup_insert_of_ne _ ne,br,t,u,write,j,v]
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl⟩
  funext i
  simp [t,u,Fusion.reg_saved,Store.put,apart]

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh

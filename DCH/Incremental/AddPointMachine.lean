module

public import DCH.Incremental.CommitCut
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Physical insertion of a fresh point into the incremental upper chain.
It handles hidden points, shared abscissae, collinearity, and an empty
chain. Query and edit routines use the same mutable red-black records. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.AddPointMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine
open BoundaryMachine NeighborPayload WindowSearchMachine
open scoped Classical

def saveInput : WorkCode := ops [.assignment (.copy 0 20),.assignment (.copy 1 24),.assignment (.copy 2 25)]
def savedInput (s : Work) := ((s.put 20 (s.reg 0)).put 24 (s.reg 1)).put 25 (s.reg 2)

def classify : Routine 26 4 := .seq 0 (saveInput.code 0) (.seq 0 (visible.bank 10) ((assign (.clear 15) : WorkCode).code 0))
def visibleRate := pairRate false+heightTest.cost+12

theorem classify_runs {ids read t S} (s : Work) (p : Point) (chain : Chain s.heap ids read t)
    (rep : Incremental.Rep (contents read t) S) (ptr : s.reg 0=root t) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u,classify.Runs s u (visibleRate*(t.depth+1)) s.size ∧ u.heap=s.heap ∧ u.reg 20=root t ∧
      u.reg 24=.scalar p.1 ∧ u.reg 25=.scalar p.2 ∧ u.reg 15=.nil ∧ u.reg 2=flag (decide (p∉upperClosure S)) := by
  let m := savedInput s
  obtain ⟨b,walk,bh,flag⟩ := visible_runs (chain.queries rep) (m.base (K:=10)) rfl p ptr x y
  let z := b.extend (m.extra (K:=10))
  let u := z.put 15 .nil
  have lift := visible.bank_runs (m.extra (K:=10)) walk
  rw [Store.extend_base] at lift
  have clear_ := ((assign (.clear 15) : WorkCode).sound 0 (show _=some u from rfl)).1
  have whole := Routine.seq_runs 0 (saveInput.sound 0 (show saveInput.exec s=some m from rfl)).1 (Routine.seq_runs 0 lift clear_)
  have sb : z.size=s.size := congrArg (fun h => h.keys.card) bh
  exact ⟨u,whole.mono (by change 6+1+((pairRate false+heightTest.cost+1)*(t.depth+1)+1+1)≤_;unfold visibleRate;nlinarith)
    (by change max s.size (max s.size z.size)≤s.size;simp [sb]),bh,
    (bank_high (K:=10) m b 20 (by decide)).trans ptr,(bank_high (K:=10) m b 24 (by decide)).trans x,
    (bank_high (K:=10) m b 25 (by decide)).trans y,rfl,flag⟩

def step : Routine 26 4 := .seq 0 classify (.seq 0 (.branch (.equal 2 15) (.skip 26 4) commitCut)
  ((assign (.copy 20 0) : WorkCode).code 0))
def insertRate := visibleRate+cutRate+8
def removed (T : Incremental.Tree) (S : Finset Point) (p : Point) :=
  if p∉upperClosure S then (obsolete p T).1.length else 0

theorem step_runs {ids read t S} (s : Work) (p : Point) (chain : Chain s.heap ids read t)
    (rep : Incremental.Rep (contents read t) S) (fresh : p∉S) (ptr : s.reg 0=root t) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u w js g,step.Runs s u (insertRate*heightLimit S.card*(removed (contents read t) S p+1)) (s.size+6) ∧
      u.reg 0=root w ∧ Change s.heap ids read t u.heap js g w ∧
      contents g w=(addPoint (contents read t) p).1 ∧ js.card ≤ ids.card+3 := by
  let T := contents read t
  obtain ⟨m,test,mh,rt,mx,my,nil_,result⟩ := classify_runs s p chain rep ptr x y
  have sm : m.size=s.size := congrArg (fun h => h.keys.card) mh
  have height := height_limit rep.wf (show T.size≤S.card+3 from rep.size_le.trans (Nat.le_add_right ..))
  have charged := Nat.mul_le_mul_left visibleRate height
  have positive : 1≤heightLimit S.card := by unfold heightLimit;omega
  by_cases outside : p∉upperClosure S
  · obtain ⟨b,w,js,g,cut,root',next,model,cap⟩ := commitCut_runs m p (mh ▸ chain) rep fresh rt mx my
    have flag_ : (Comparison.equal 2 15).target m=some false := by simp [Comparison.target,result,outside,nil_,flag]
    have branch_ := Routine.branch_runs (P:=Routine.skip 26 4) flag_ cut
    let u := b.put 0 (b.reg 20)
    have end_ := ((assign (.copy 20 0) : WorkCode).sound 0 (show _=some u from rfl)).1
    have whole := Routine.seq_runs 0 test (Routine.seq_runs 0 branch_ end_)
    have sb := cut.output_size
    have yes := (bracket_correct rep p).mpr outside
    refine ⟨u,w,js,g,whole.mono ?_ ?_,root',mh ▸ next,?_,cap⟩
    · simp only [removed,ite_eq_left outside]
      change visibleRate*(t.depth+1)+1+(cutRate*heightLimit S.card*((obsolete p T).1.length+1)+1+1+1)≤
        insertRate*heightLimit S.card*((obsolete p T).1.length+1)
      unfold insertRate;nlinarith [Nat.zero_le ((visibleRate+8)*heightLimit S.card*(obsolete p T).1.length)]
    · omega
    · simpa only [addPoint,yes,reduceIte] using model
  · have flag_ : (Comparison.equal 2 15).target m=some true := by simp [Comparison.target,result,outside,nil_,flag]
    have branch_ := Routine.branch_runs (Q:=commitCut) flag_ (Routine.skip_runs m)
    let u := m.put 0 (m.reg 20)
    have end_ := ((assign (.copy 20 0) : WorkCode).sound 0 (show _=some u from rfl)).1
    have whole := Routine.seq_runs 0 test (Routine.seq_runs 0 branch_ end_)
    have no := mt (bracket_correct rep p).mp outside
    have same : Change s.heap ids read t m.heap ids read t := by rw [mh];exact Change.refl chain
    refine ⟨u,t,ids,read,whole.mono ?_ ?_,rt,same,?_,Nat.le_add_right ..⟩
    · simp only [removed,ite_eq_right outside,Nat.zero_add,Nat.mul_one]
      change visibleRate*(t.depth+1)+1+(0+1+1+1) ≤ insertRate*heightLimit S.card
      unfold insertRate;nlinarith [Nat.zero_le (cutRate*heightLimit S.card)]
    · omega
    · simp [addPoint,no]

end DCH.Incremental.AddPointMachine

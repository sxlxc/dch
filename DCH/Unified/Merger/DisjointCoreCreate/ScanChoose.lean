module
public import DCH.Unified.Merger.DisjointCoreCreate.ScanStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore.InitLane (first)
open DisjointCore PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep
variable {s : Mem} {h : Heap} {xs ys : List Loc} {p q : Loc}

def keep := lift (commit.toRoutine 8)
def reject := lift (discard.toRoutine 8)
def checkTurn := seq test (branch 0 7 keep reject)
def body := branch 1 8 keep (seq (lift (rRead 1 9 3)) (branch 3 8 keep checkTurn))
def rate := predClock polyOrient + 50

def result (xs ys : List Loc) :=
  xs.foldl (fun acc v => push v.point acc) (ys.map Loc.point)

def Progress (s : Mem) (h : Heap) (xs ys : List Loc) :=
  ∃ t us vs, Run body s t rate s.size ∧ At t h us vs ∧ Valid h us vs ∧
    result xs ys = result us vs ∧ us ++ vs ⊆ xs ++ ys ∧
    2*us.length+vs.length < 2*xs.length+ys.length

theorem advance (ok : Valid h (p::xs) ys)
    (eq : push p.point (ys.map Loc.point) = p.point :: ys.map Loc.point)
    (go : ∃ t, Run body s t rate s.size ∧ At t h xs (p::ys)) :
    Progress s h (p::xs) ys := by
  obtain ⟨t,run,a⟩ := go
  refine ⟨_,_,_,run,a,ok.move,?_,List.perm_middle.subset,by simp;omega⟩
  simp only [result,List.foldl_cons,eq,List.map_cons]

theorem unequal (ok : Valid h (p::xs) (q::ys)) : cmp p.point q.point ≠ .eq :=
  ok.distinct p (by simp) q (by simp) fun e =>
    ok.parts.2.2 _ List.mem_cons_self (by simp [ids,e])

theorem progress (a : At s h (p::xs) ys) (ok : Valid h (p::xs) ys) :
    Progress s h (p::xs) ys := by
  cases ys with
  | nil =>
    obtain ⟨t,call,post⟩ := commit_runs a ok
    have z : s.reg 1 = s.reg 8 := a.stack.trans a.nil.symm
    exact advance ok rfl ⟨_,(yes z call).mono (by unfold rate;omega) le_rfl,post⟩
  | cons q ys =>
    have ne : s.reg 1 ≠ s.reg 8 := by simp [a.stack,a.nil,first,front,optPtr]
    obtain ⟨u,read,mid,n⟩ := peek a ok
    have sz := mid.size.trans a.size.symm
    have finish {v : Mem} {k : ℕ} (go : Run (branch 3 8 keep checkTurn) u v k u.size)
        (limit : 1+1+k+1 ≤ rate) : Run body s v rate s.size :=
      (no ne ((read.then go).mono le_rfl (max_le le_rfl sz.le))).mono limit le_rfl
    have diff := unequal ok
    cases ys with
    | nil =>
      have z : u.reg 3 = u.reg 8 := n.trans mid.nil.symm
      obtain ⟨t,call,post⟩ := commit_runs mid ok
      exact advance ok (by simp [push,action,diff])
        ⟨_,finish (yes z call) (by unfold rate;omega),post⟩
    | cons r ys =>
      have nz : u.reg 3 ≠ u.reg 8 := by simp [n,mid.nil,first,front,optPtr]
      obtain ⟨v,probe,atV,cur,out⟩ := test_runs mid ok n
      have sz' := atV.size.trans mid.size.symm
      have close {t : Mem} {k : ℕ} (go : Run (branch 0 7 keep reject) v t k v.size)
          (le : k ≤ 8) : Run body s t rate s.size :=
        finish (no nz ((probe.then go).mono le_rfl (max_le le_rfl sz'.le)))
          (by unfold rate;omega)
      by_cases e : MergerInit.turn p.point q.point r.point = .lt
      · have z : v.reg 0 = v.reg 7 := by rw [out,atV.lt,e]
        obtain ⟨t,call,post⟩ := commit_runs atV ok
        unfold MergerInit.turn at e
        exact advance ok (by simp [push,action,diff,e]) ⟨_,close (yes z call) le_rfl,post⟩
      have z : v.reg 0 ≠ v.reg 7 := by simp [atV.lt,out,value_inj,e]
      obtain ⟨t,call,post⟩ := discard_runs atV ok cur
      refine ⟨_,_,_,close (no z call) (by decide),post,ok.pop,?_,
        ((List.sublist_cons_self q (r::ys)).append_left (p::xs)).subset,by simp⟩
      unfold MergerInit.turn at e
      have hp : push p.point ((q::r::ys).map Loc.point) =
          push p.point ((r::ys).map Loc.point) := by
        rw [List.map_cons,push];simp only [List.map_cons,action,diff,e,↓reduceIte]
      simp only [result,List.foldl_cons,hp]

end Sweep

end DCH.Unified.Merger.DisjointCoreCreate

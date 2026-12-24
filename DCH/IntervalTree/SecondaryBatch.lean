module

public import DCH.IntervalTree.SecondaryStore
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Install an entire chunk at the selected resident node. Membership
and rebuilding operate on its red-black registry, including repeated
lines during a batch of overlapping reports. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.SecondaryStore
open Cslib.Algorithms.Lean Parametric Rebuild RBTree RBNode
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def lookup (k : Columns.Dictionary.Key) : Columns.Dictionary.Store → TimeM ℕ (Option Columns.Dictionary.Key)
  | .nil => ⟨none,1⟩
  | .node _ l v r =>
    match compare k v with
    | .eq => ⟨some v,1⟩
    | .lt => let a := lookup k l; ⟨a.ret,a.time+1⟩
    | .gt => let a := lookup k r; ⟨a.ret,a.time+1⟩

theorem lookup_spec (k : Columns.Dictionary.Key) (t : Columns.Dictionary.Store) :
    (lookup k t).ret = t.find? (compare k) ∧ (lookup k t).time ≤ t.depth+1 := by
  induction t with
  | nil => exact ⟨rfl,le_rfl⟩
  | node c l p r il ir =>
    cases cmp : compare k p <;> simp [lookup,RBNode.find?,cmp,il.1,ir.1,RBNode.depth] <;> omega

theorem lookup_ok (p : Point) (t : Columns.Dictionary.Store) (vf : t.WF compare) :
    ((lookup (toLex p) t).ret.isSome ↔ p ∈ Columns.Dictionary.contents t) ∧
      (lookup (toLex p) t).time ≤ 2*logBudget (Columns.Dictionary.contents t).card+1 := by
  obtain ⟨val,cost⟩ := lookup_spec (toLex p) t
  have bound := vf.depth_bound
  rw [Columns.Dictionary.size_eq_card _ vf,Nat.log2_eq_log_two] at bound
  have log := Nat.log_le_clog 2 ((Columns.Dictionary.contents t).card+1)
  refine ⟨?_,by unfold logBudget; omega⟩
  rw [val,Columns.Dictionary.mem_contents,Option.isSome_iff_exists]
  constructor
  · rintro ⟨a,found⟩
    have eq := compare_eq_iff_eq.mp (find?_some_eq_eq (Option.mem_def.mpr found))
    exact eq ▸ find?_some_mem (Option.mem_def.mpr found)
  · intro present
    exact ⟨_,vf.out.1.find?_some.mpr ⟨present,compare_eq_iff_eq.mpr rfl⟩⟩

def put (hp : VerticalHeap H D) (s : State H) (p : Point) : TimeM ℕ (State H) :=
  let haveIt := lookup (toLex p) s.members
  if haveIt.ret.isSome then ⟨s,haveIt.time+1⟩
  else let out := insert hp s p; ⟨out.ret,haveIt.time+out.time+1⟩

theorem put_ok (hp : VerticalHeap H D) (s : State H) (v : s.Valid hp) (p : Point) :
    let out := put hp s p
    out.ret.Valid hp ∧ Columns.Dictionary.contents out.ret.members = Insert.insert p (Columns.Dictionary.contents s.members) ∧
      out.time+credit hp out.ret ≤ credit hp s+(6*hp.factor+29)*logBudget (s.epoch.live+1) := by
  have ⟨exists',work⟩ := lookup_ok p s.members v.1
  rw [v.2.1] at work
  have more := logBudget_mono (Nat.le_succ s.epoch.live)
  have pos : 1 ≤ logBudget (s.epoch.live+1) := Nat.le_add_right 1 _
  by_cases haveIt : (lookup (toLex p) s.members).ret.isSome
  · simp only [put,haveIt,ite_true,Finset.insert_eq_of_mem (exists'.mp haveIt)]
    exact ⟨v,trivial,by nlinarith⟩
  · have fresh := mt exists'.mpr haveIt
    obtain ⟨valid,eq,cost⟩ := insert_ok hp v p fresh
    simpa only [put,haveIt,Bool.false_eq_true,ite_false] using And.intro valid (And.intro eq (show
      (lookup (toLex p) s.members).time + (insert hp s p).time + 1 + credit hp (insert hp s p).ret ≤ _
      by nlinarith))

def batch (hp : VerticalHeap H D) (s : State H) : List Point → TimeM ℕ (State H)
  | [] => ⟨s,1⟩
  | p::ps =>
    let first := put hp s p
    let next := batch hp first.ret ps
    ⟨next.ret,first.time+next.time+1⟩

theorem batch_ok (hp : VerticalHeap H D) (s : State H) (v : s.Valid hp) (ps : List Point) :
    let out := batch hp s ps
    out.ret.Valid hp ∧ Columns.Dictionary.contents out.ret.members = Columns.Dictionary.contents s.members ∪ ps.toFinset ∧
      out.time+credit hp out.ret ≤ credit hp s+ps.length*((6*hp.factor+29)*logBudget (s.epoch.live+ps.length)+1)+1 := by
  induction ps generalizing s with
  | nil => simpa [batch,Nat.add_comm] using v
  | cons p ps ih =>
    have ⟨first,eq,price⟩ := put_ok hp s v p
    obtain ⟨ok,all,total⟩ := ih _ first
    have count := Finset.card_insert_le p (Columns.Dictionary.contents s.members)
    rw [←eq,first.2.1,v.2.1] at count
    have cap : (put hp s p).ret.epoch.live+ps.length ≤ s.epoch.live+(p::ps).length := by simp; omega
    have unit := Nat.mul_le_mul_left (6*hp.factor+29) (logBudget_mono cap)
    have whole := Nat.mul_le_mul_left ps.length (Nat.add_le_add_right unit 1)
    have hd := Nat.mul_le_mul_left (6*hp.factor+29) (logBudget_mono
      (show s.epoch.live+1 ≤ s.epoch.live+(p::ps).length by simp))
    refine ⟨ok,by simpa [batch,eq,Finset.union_insert] using all,?_⟩
    change (put hp s p).time+(batch hp (put hp s p).ret ps).time+1+credit hp (batch hp (put hp s p).ret ps).ret ≤ _
    rw [show (p::ps).length*((6*hp.factor+29)*logBudget (s.epoch.live+(p::ps).length)+1) =
      ps.length*((6*hp.factor+29)*logBudget (s.epoch.live+(p::ps).length)+1)+
      ((6*hp.factor+29)*logBudget (s.epoch.live+(p::ps).length)+1) from Nat.succ_mul ..]
    omega

end DCH.IntervalTree.SecondaryStore

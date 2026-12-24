module
public import DCH.Unified.Merger.DisjointCoreCreate.ExitMatch
public import DCH.Unified.Merger.DisjointCoreCreate.BackResolve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.Back
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore Archive Anchors MergerBands.Gaps
open TieBookWrapper (Mem Heap Row Micro)
open FingerTree24Mut (Step)
open scoped Classical

/-- The opposite cursor is in port zero, the symbolic exit in port one.
The point rows in a symbolic column may be temporary. Only cache addresses
read through permanent locators are copied to the new line. -/
def seekExit : TieBookWrapper.Code := .seq 8 (probe.toRoutine 8)
  (.branch (.equal 10 11) (find 1) (find 3))

variable {s : Mem} {p q a : Loc} {b : Option Loc} {n : ℕ}

theorem seekExit_runs (col : column s.heap (s.reg 1) (exitColumn p q a b))
    (path : Reaches s.heap a (s.reg 0) n) :
    ∃ u, seekExit.Runs s u (28*n+40) s.size ∧ u.heap = s.heap ∧
      u.reg 2 = s.reg 2 ∧ u.reg 3 = s.reg 3 ∧ u.reg 8 = .ptr a.addr ∧
      u.reg 1 = s.reg 1 := by
  obtain ⟨i,ptr,desc⟩ := col
  have flag {r : Row} (lk : s.heap.lookup i = some r) (x : ℝ) (val : r 0 = .scalar x) :
      (probe.toRoutine 8).Runs s ((s.put 10 (.scalar x)).put 11 (.scalar 0)) 3 s.size :=
    (Step.sound _ _ (by simp +decide [probe,Step.exec,ptr,lk,val])).1
  cases b with
  | none =>
    obtain ⟨_,_,lk,z,e,tag⟩ := desc
    let w := (s.put 10 (.scalar 0)).put 11 (.scalar 0)
    have same : (Comparison.equal 10 11).target w = some true := by
      simp +decide [Comparison.target,w,Store.put]
    obtain ⟨u,go,h,k,l,r,v⟩ := find_runs (s:=w) ptr lk e tag path
    exact ⟨_,(Routine.seq_runs 8 (flag lk 0 z) (Routine.branch_runs (Q:=find 3) same go)).mono
      (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),h,l,r,v,k⟩
  | some b =>
    obtain ⟨_,_,_,_,_,lk,z,_,_,e,_,_,_,tag,_⟩ := desc
    let w := (s.put 10 (.scalar 1)).put 11 (.scalar 0)
    have diff : (Comparison.equal 10 11).target w = some false := by
      simp +decide [Comparison.target,w,Store.put]
    obtain ⟨u,go,h,k,l,r,v⟩ := find_runs (s:=w) ptr lk e tag path
    exact ⟨_,(Routine.seq_runs 8 (flag lk 1 z) (Routine.branch_runs (P:=find 1) diff go)).mono
      (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),h,l,r,v,k⟩

def exitArgs (hi : Bool) : Micro := .seqList [
  .read 8 2 10,.read 1 0 12,.const 0 13,
  .ifEq 12 13 (.clear 11) (.seq (.read 8 1 9) (.read 9 2 11)),
  .copy 2 1,.copy 3 2,.copy (if hi then 1 else 2) 0]

def HitLink (h : Heap) (a : Loc) (b : Option Loc) :=
  cacheLink h a ∧ ∀ v ∈ b, Link h a v ∧ cacheLink h v

theorem exitArgs_runs (hi : Bool) (col : column s.heap (s.reg 1) (exitColumn p q a b))
    (hit : HitLink s.heap a b) (cur : s.reg 8 = .ptr a.addr)
    (l : s.reg 2 = .ptr p.addr) (r : s.reg 3 = .ptr q.addr) :
    ∃ u, ((exitArgs hi).toRoutine 8).Runs s u 16 s.size ∧ u.heap = s.heap ∧
      u.reg 0 = .ptr (endpoint hi p q).addr ∧ u.reg 1 = .ptr p.addr ∧ u.reg 2 = .ptr q.addr ∧
      u.reg 10 = .ptr a.cache ∧ u.reg 11 = optPtr (b.map Loc.cache) := by
  obtain ⟨i,ptr,desc⟩ := col
  obtain ⟨⟨ra,la,ca⟩,more⟩ := hit
  let base (x : ℝ) := ((s.put 10 (.ptr a.cache)).put 12 (.scalar x)).put 13 (.scalar 0)
  let done_ (u : Mem) := ((u.put 1 (.ptr p.addr)).put 2 (.ptr q.addr)).put 0 (.ptr (endpoint hi p q).addr)
  cases b with
  | none =>
    obtain ⟨_,_,lk,z,_⟩ := desc
    have ev : (exitArgs hi).exec s = some (done_ ((base 0).put 11 .nil)) := by
      cases hi <;> simp +decide [exitArgs,Step.seqList,Step.exec,ptr,lk,z,cur,la,ca,l,r,
        Store.put,done_,base,endpoint]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | some b =>
    obtain ⟨_,_,_,_,_,lk,z,_⟩ := desc
    obtain ⟨⟨⟨_,rd,next_⟩,_⟩,_,lb,cb⟩ := more b rfl
    obtain rfl := Option.some.inj (rd.symm.trans la)
    have ev : (exitArgs hi).exec s =
        some (done_ (((base 1).put 9 (.ptr b.addr)).put 11 (.ptr b.cache))) := by
      cases hi <;> simp +decide [exitArgs,Step.seqList,Step.exec,ptr,lk,z,cur,la,ca,l,r,
        Store.put,done_,base,endpoint,next_,lb,cb]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCoreCreate.Back

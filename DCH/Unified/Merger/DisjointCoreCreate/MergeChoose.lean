module
public import DCH.Unified.Merger.DisjointCoreCreate.MergeStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

variable {s t : Mem} {i j : R} {p q : MergerInit.Machine.Code} {k : ℕ}

theorem yes (e : s.reg i = s.reg j) (go : Run p s t k s.size) :
    Run (branch i j p q) s t (k+1) s.size :=
  (cond (b:=true) (p:=p) (q:=q) (by simp [e]) go).mono le_rfl (max_le le_rfl le_rfl)

theorem no (e : s.reg i ≠ s.reg j) (go : Run q s t k s.size) :
    Run (branch i j p q) s t (k+1) s.size :=
  (cond (b:=false) (p:=p) (q:=q) (by simp [e]) go).mono le_rfl (max_le le_rfl le_rfl)

namespace Merge

def order (a b : Loc) := before a.point b.point
abbrev mix (xs ys : List Loc) := List.merge xs ys order

variable {h : Heap} {xs ys zs : List Loc}

theorem choose (a : At s h xs ys zs) (l : Stream h xs) (r : Stream h ys)
    (ok : ∀ v ∈ zs, Ready h v) (nz : mix xs ys ≠ [])
    (sep : ∀ v ∈ mix xs ys, v.addr ∉ ids zs) :
    ∃ t x us vs, Run step s t rate s.size ∧ mix xs ys = x :: mix us vs ∧
      Stream h us ∧ Stream h vs ∧ At t h us vs (x::zs) ∧ Ready h x := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact (nz (by simp [mix])).elim
    | cons y ys =>
      obtain ⟨t,run,post⟩ := right_run a r (sep y (by simp [mix]))
      have z : s.reg 0 = s.reg 8 := a.left.trans a.nil.symm
      have go : Run step s t (9+1) s.size := yes z run
      exact ⟨t,y,[],ys,go.mono (by unfold rate;omega) le_rfl,by simp [mix],l,r.2.2,post,r.1⟩
  | cons x xs =>
    have ne : s.reg 0 ≠ s.reg 8 := by simp [a.left,a.nil,first,front,optPtr]
    cases ys with
    | nil =>
      obtain ⟨t,run,post⟩ := left_run a l (sep x (by simp [mix]))
      have z : s.reg 1 = s.reg 8 := a.right.trans a.nil.symm
      have go : Run step s t (9+1+1) s.size := no ne (yes z run)
      exact ⟨t,x,xs,[],go.mono (by unfold rate;omega) le_rfl,by simp [mix],l.2.2,r,post,l.1⟩
    | cons y ys =>
      have ny : s.reg 1 ≠ s.reg 8 := by simp [a.right,a.nil,first,front,optPtr]
      have perm : (mix (x::xs) (y::ys)).Perm ((x::xs) ++ (y::ys)) := List.merge_perm_append _
      have fx := sep x (perm.mem_iff.mpr (by simp))
      have fy := sep y (perm.mem_iff.mpr (by simp))
      obtain ⟨u,test,mid,res⟩ := probe a l.1 r.1 ok fx fy
      have sz : u.size = s.size := by simp [Store.size,mid.heap,a.heap]
      have finish (v) (go : Run (branch 6 7 (takeOne 1) (takeOne 0)) u v 10 u.size) :
          Run step s v rate s.size := by
        have call : Run decideSide s v _ s.size :=
          (test.then go).mono le_rfl (max_le le_rfl sz.le)
        exact (no (p:=takeOne 1) ne (no (p:=takeOne 0) ny call)).mono
          (by unfold rate;omega) le_rfl
      by_cases e : cmp x.point y.point = .gt
      · obtain ⟨t,run,post⟩ := right_run mid r fy
        have z : u.reg 6 = u.reg 7 := by rw [res,mid.gt,e]
        refine ⟨t,y,x::xs,ys,finish _ (yes z run),?_,l,r.2.2,post,r.1⟩
        exact List.cons_merge_cons_neg order _ _ (by simp [order,before,e])
      obtain ⟨t,run,post⟩ := left_run mid l fx
      have z : u.reg 6 ≠ u.reg 7 := by simp [res,mid.gt,value_inj,e]
      refine ⟨t,x,xs,y::ys,finish _ (no z run),?_,l.2.2,r,post,l.1⟩
      exact List.cons_merge_cons_pos order _ _ (by simp [order,before,e])

end Merge

end DCH.Unified.Merger.DisjointCoreCreate

module

public import DCH.Incremental.Credit
public import DCH.IntervalTree.Vertical
import Mathlib.Tactic

/-! Arbitrary-line searches in the base of the vertical-query bootstrap.
A finite right endpoint is attained by the last surviving vertex left of
the query. At ties the line active immediately afterwards has the least
slope of all the attaining lines. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Kinetic Merger Parametric Envelope IntervalTree Cslib.Algorithms.Lean

private theorem left_keep {T S} (rep : Rep T S) (q : Point) {v : Neighbors} (vt : v ∈ T) :
    keep true q v = true ↔ key v < q.1 ∧ v.point ∈ upperVertices (insert q S : Finset Point) := by
  by_cases h : key v < q.1
  · have ne : q ≠ v.point := fun e => h.ne (congrArg Prod.fst e.symm)
    simp [keep,h,(rep.valid _ vt).withSingleton_of_ne q ne]
  · simp [keep,h]

def contact (T : Tree) (q : Point) : TimeM ℕ (Option Point) :=
  let (v,n) := boundary true (keep true q) T
  ⟨v.map Neighbors.point,n+1⟩

private theorem right_le {S t p q} (hp : RightActive S p t) (hq : q ∈ S)
    (eq : dual p t = dual q t) : p.1 ≤ q.1 := by
  obtain ⟨_,u,lt,atU⟩ := hp
  have le := atU q hq
  unfold dual at eq le
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hn)]

private theorem no_between {S : Finset Point} {l q v : Point} {t : ℝ}
    (lp : l ∈ S) (qp : q ∈ S) (eq : dual l t = dual q t) (act : t ∈ activity S l)
    (vv : v ∈ upperVertices S) (lv : l.1 < v.1) (vq : v.1 < q.1) : False := by
  have s := upperVertex_slopes vv lp qp lv vq
  have h := act v (upperVertices_subset _ vv)
  have k : dual q t ≤ dual v t := eq ▸ h
  exact s.not_ge (((dual_le_right lv t).mp h).trans ((dual_le_left vq t).mp k))

theorem contact_ok {T S} (rep : Rep T S) (q : Point) (feasible : (activity S q).Nonempty) :
    BoundAnswer S q (contact T q).ret := by
  let v := (boundary true (keep true q) T).1
  have best : Best true (keep true q) T v := boundary_spec rep.wf.out.1 true _ (by
    intro a ha b hb hl test
    obtain ⟨lt,old⟩ := (left_keep rep q hb).mp test
    exact (left_keep rep q ha).mpr ⟨hl.trans lt,surviving_left (rep.valid _ ha).vertex old hl lt⟩)
  have out : (contact T q).ret = v.map Neighbors.point := rfl
  obtain ⟨cand,valid⟩ := boundAnswer_exists S q
  cases cand with
  | none =>
    have empty : v=none := by
      cases hv : v with
      | none => rfl
      | some a =>
        obtain ⟨mem,keep⟩ := best.1 a (Option.mem_def.mpr hv)
        have lt := ((left_keep rep q mem).mp keep).1
        have m := upperVertices_subset _ (rep.valid _ mem).vertex
        have bound := Finset.inf_le (f := fun p => lineBound p q) m
        change rightBound S q ≤ lineBound a.point q at bound
        rw [←valid.1] at bound
        simp [value,lineBound,show a.point.1 < q.1 from lt] at bound
    rwa [out,empty]
  | some b =>
    obtain ⟨bm,bx⟩ := valid.2 b rfl
    let t := edgeSlope b q
    have bound : rightBound S q = ↑t := by simpa [value,lineBound,bx,t] using valid.1.symm
    have aq := ((rightBound_eq_iff feasible).mp bound).1
    have eqb : dual b t = dual q t := dual_eq_slope bx
    let U := insert q S
    have uq : q ∈ U := Finset.mem_insert_self ..
    have ub : b ∈ U := Finset.mem_insert_of_mem bm
    have qActive : t ∈ activity U q := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | h; exact le_rfl; exact aq z h
    obtain ⟨a⟩ := rightAnswer_exists U ⟨q,uq⟩ t
    have eq : dual a.line t = dual q t := le_antisymm (a.active q uq) (qActive _ a.stored)
    have ax := (right_le a.rightActive ub (eq.trans eqb.symm)).trans_lt bx
    have an : a.line ≠ q := fun e => ax.ne (congrArg Prod.fst e)
    have am := (Finset.mem_insert.mp a.stored).resolve_left an
    have av := a.rightActive.vertex a.stored
    obtain ⟨u,ut,eu⟩ := rep.complete _ (mem_vertexFinset.mp (JoinDelete.visible_in_child
      (Finset.subset_insert ..) am (mem_vertexFinset.mpr av)))
    obtain ⟨z,hz,le⟩ := best.2 u ut ((left_keep rep q ut).mpr ⟨by simpa [key,eu] using ax,eu ▸ av⟩)
    obtain ⟨zt,k⟩ := best.1 z hz
    obtain ⟨zq,zv⟩ := (left_keep rep q zt).mp k
    have ale : a.line.1 ≤ z.point.1 := by simpa [key,eu] using le
    have ea := upperVertex_x_injective av zv (ale.eq_of_not_lt
      (fun lt => no_between a.stored uq eq a.active zv lt zq))
    rw [out,Option.mem_def.mp hz]
    simp only [Option.map_some]
    rw [←ea]
    refine ⟨?_,fun _ he => Option.some.inj he ▸ ⟨am,ax⟩⟩
    have slope : edgeSlope a.line q = t := by
      unfold edgeSlope; rw [div_eq_iff (sub_pos.mpr ax).ne']; unfold dual at eq; linarith
    simp [value,lineBound,ax,slope,bound]

theorem contact_cost {T S} (rep : Rep T S) (q : Point) :
    (contact T q).time ≤ 2*logBudget S.card+2 := by
  have h := boundary_cost true (keep true q) T
  have hd := rep.depth_le
  have le := Nat.log_le_clog 2 (S.card+1)
  rw [←Nat.log2_eq_log_two] at le
  change _+1 ≤ 2*(1+Nat.clog 2 (S.card+1))+2
  omega

end DCH.Incremental

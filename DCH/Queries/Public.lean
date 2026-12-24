module

public import DCH.Queries.Classify
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Tactic

/-! Reduction of all three public queries to a fixed number of
directional vertical and arbitrary-line searches. Empty and singleton sets,
vertical sides, collinearities and coincident supporting rays are included. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open Set IntervalTree Cslib.Algorithms.Lean

def checkSingleton (o : Oracles) (n : ℕ) (q : Point) : TimeM ℕ Bool := do
  TimeM.tick 1
  if n = 1 then
    let p ← o.vertical .east false 0
    return decide (p = some q)
  else return false

theorem checkSingleton_correct {o S} (h : Oracles.Valid o S) (q : Point) :
    (checkSingleton o S.card q).ret = true ↔ S = {q} := by
  by_cases eq : S.card = 1
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp eq
    have d := h.vertical .east false 0
    have same : (o.vertical .east false 0).ret = some p := by
      cases e : (o.vertical .east false 0).ret with
      | none => simp [e,chartSet,Frame.apply,DirectionalAnswer] at d
      | some a =>
        rw [e] at d
        obtain ⟨m,_⟩ := d
        have := Finset.mem_singleton.mp (by simpa [chartSet,Frame.apply] using m : a ∈ ({p} : Finset Point))
        rw [this]
    simp [checkSingleton,same]
  · simp [checkSingleton,eq]
    exact fun e => eq (e ▸ Finset.card_singleton _)

def tangent (o : Oracles) (n : ℕ) (q : Point) : TimeM ℕ Answer := do
  TimeM.tick 1
  if n = 0 then return .empty
  if ← checkSingleton o n q then return .vertex .isolated
  let cs ← o.enumerate q Frame.all
  TimeM.tick (6*cs.length+2)
  return classify cs q

theorem tangent_correct {o S} (valid : Oracles.Valid o S) (q : Point) :
    ValidAnswer S (.tangent q) (tangent o S.card q).ret := by
  by_cases empty : S.card = 0
  · simpa [tangent,empty,ValidAnswer] using Finset.card_eq_zero.mp empty
  by_cases one : S = {q}
  · have yes := (checkSingleton_correct valid q).mpr one
    have ret : (tangent o S.card q).ret = .vertex .isolated := by simp [tangent,empty,yes]
    rw [ret,one]
    simp [ValidAnswer,IncidentNeighbors]
  · have no := Bool.eq_false_iff.mpr (fun h => one ((checkSingleton_correct valid q).mp h))
    have hn : (S.erase q).Nonempty := by
      by_contra! e
      have sub : S ⊆ {q} := by
        intro p hp
        by_contra neq
        simpa [e] using Finset.mem_erase.mpr ⟨(by simpa using neq : p ≠ q),hp⟩
      rcases Finset.subset_singleton_iff.mp sub with he | he
      · exact empty (he ▸ rfl)
      · exact one he
    have comp : Complete (o.enumerate q Frame.all).ret S q :=
      fun a ha ne d ray => Oracles.enumerate_complete valid ha ne ray
    simpa [tangent,empty,no] using classify_correct (fun _ => Oracles.enumerate_sound valid q) comp hn

theorem tangent_cost {o K} (h : Oracles.Budget o K) (n : ℕ) (q : Point) :
    (tangent o n q).time ≤ 25*K+84 := by
  have bounds := Oracles.enumerate_bound h q
  have chk : (checkSingleton o n q).time ≤ K+1 := by
    have := h.1 .east false 0
    by_cases e : n = 1 <;> simp [checkSingleton,e]
    omega
  by_cases e : n = 0
  · simp [tangent,e]
  · cases flag : (checkSingleton o n q).ret <;> simp [tangent,e,flag] <;> omega

theorem neighbor_of_tangent {S q ans} (legal : (HullOp.neighbor q).legal S)
    (t : ValidAnswer S (.tangent q) ans) (empty : S=∅ → ans=.empty) :
    ValidAnswer S (.neighbor q) ans := by
  cases ans
  case empty => exact t
  case vertex ns => exact t
  case outside l r =>
    rcases legal with he | ex
    · exact Answer.noConfusion (empty he)
    · exact (t.1 ex.1).elim
  case interior =>
    rcases legal with he | ex
    · exact Answer.noConfusion (empty he)
    · exact (Set.disjoint_left.mp (disjoint_interior_extremePoints _) t ex).elim
  case edge f =>
    rcases legal with he | ex
    · exact Answer.noConfusion (empty he)
    · obtain ⟨diff,mem,cf⟩ := t
      have both {b : Bool} (h : Contact (convexHull ℝ (S : Set Point)) f.a f.b b f) :
          f.a ∈ convexHull ℝ (S : Set Point) ∧ f.b ∈ convexHull ℝ (S : Set Point) :=
        ⟨(h.2.2.2 ▸ left_mem_segment ℝ f.a f.b : f.a ∈ _ ∩ {p | turn f.a f.b p = 0}).1,
         (h.2.2.2 ▸ right_mem_segment ℝ f.a f.b : f.b ∈ _ ∩ {p | turn f.a f.b p = 0}).1⟩
      obtain ⟨ha,hb⟩ := cf.elim both both
      obtain ⟨l,r⟩ := (mem_extremePoints.mp ex).2 f.a ha f.b hb mem
      exact (diff (l.trans r.symm)).elim
  all_goals exact t.elim

theorem neighbor_correct {o S} (valid : Oracles.Valid o S) {q : Point} (legal : (HullOp.neighbor q).legal S) :
    ValidAnswer S (.neighbor q) (tangent o S.card q).ret :=
  neighbor_of_tangent legal (tangent_correct valid q) (fun e => by simp [tangent,e])

def up (d : Point) : Frame :=
  if 0 < d.2 then .east else if d.2 < 0 then .west else if 0 < d.1 then .north else .south

theorem up_pos {d : Point} (ne : d ≠ 0) : 0 < ((up d).apply d).2 := by
  unfold up
  split
  next h => exact h
  split
  next h => exact neg_pos.mpr h
  split
  next h => exact h
  next _ =>
    change 0 < -d.1
    by_contra! h
    apply ne
    ext <;> dsimp at * <;> linarith

theorem frame_dot (k : Frame) (a b : Point) : dot (k.apply a) (k.apply b) = dot a b := by
  cases k <;> simp [Frame.apply,dot,add_comm]

def extreme (o : Oracles) (d : Point) : TimeM ℕ Answer := do
  let k := up d
  let normal := k.apply d
  let a ← o.vertical k false (-normal.1/normal.2)
  TimeM.tick 1
  return a.elim .empty (fun p => .extreme (k.inverse.apply p))

/-- Only the directional result in the chart actually visited by the
public program is required. At zero all stored points maximize the product. -/
theorem extreme_of_directional {S : Finset Point} (d : Point) (a : Option Point)
    (h : DirectionalAnswer (chartSet S (up d) false) (-((up d).apply d).1/((up d).apply d).2) a) :
    ValidAnswer S (.extreme d) (a.elim .empty (fun p => .extreme ((up d).inverse.apply p))) := by
  let k := up d
  let u := k.apply d
  let t := -u.1/u.2
  change DirectionalAnswer (S.image k.apply) t a at h
  cases a with
  | none => exact Finset.image_eq_empty.mp h
  | some a =>
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp h.1
    change k.inverse.apply a ∈ S ∧ ∀ z ∈ S, dot d z ≤ dot d (k.inverse.apply a)
    rw [←ep,Frame.cancel]
    refine ⟨hp,fun z hz => ?_⟩
    by_cases ne : d=0
    · simp [ne,dot]
    have pos := up_pos ne
    have dualDot (p : Point) : u.2*dual (k.apply p) t = -dot d p := by
      rw [←frame_dot k d p]
      change u.2*((k.apply p).1*(-u.1/u.2)-(k.apply p).2) = -(u.1*(k.apply p).1+u.2*(k.apply p).2)
      field_simp [show u.2 ≠ 0 from pos.ne']
      ring
    have le := mul_le_mul_of_nonneg_left (h.2.1 _ (Finset.mem_image_of_mem k.apply hz)) pos.le
    rw [←ep] at le
    change u.2*dual (k.apply p) t ≤ u.2*dual (k.apply z) t at le
    simpa only [dualDot,neg_le_neg_iff] using le

theorem extreme_correct_all {o S} (valid : Oracles.Valid o S) (d : Point) :
    ValidAnswer S (.extreme d) (extreme o d).ret :=
  extreme_of_directional d _ (valid.vertical (up d) false _)

theorem extreme_correct {o S} (valid : Oracles.Valid o S) {d : Point} (_ne : d ≠ 0) :
    ValidAnswer S (.extreme d) (extreme o d).ret := extreme_correct_all valid d

theorem extreme_cost {o K} (rate : Oracles.Budget o K) (d : Point) : (extreme o d).time ≤ K+1 := by
  exact Nat.add_le_add_right (rate.1 _ _ _) 1

end DCH.Primal

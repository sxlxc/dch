module

public import DCH.Lower.HullTree

@[expose] public section

noncomputable section

namespace DCH.Lower

open AlgebraicTree RealRAM

def insertedPoint {ι : Type} (x : ι → ℝ) (k : ι × ℕ) : Point :=
  (x k.1,-(x k.1)^2-k.2)

def queryDirection {ι : Type} (x : ι → ℝ) (i : ι) : Point := (2*x i,1)

def hullKeys {ι : Type} (xs : List (ι × ℕ)) (ys : List ι) (mode : TestMode) :=
  xs.map (fun i => HullKey.insert i.1 i.2) ++ ys.map (fun i => HullKey.query i mode)

theorem operation_hullKeys {ι : Type} (x : ι → ℝ) (xs : List (ι × ℕ)) (ys : List ι)
    (mode : TestMode) : (hullKeys xs ys mode).map (HullKey.operation x) =
      (xs.map (insertedPoint x)).map insertOp ++ (ys.map (queryDirection x)).map extremeOp := by
  simp [hullKeys,HullKey.operation,insertedPoint,queryDirection,Function.comp_def]

theorem accept_hullKeys {ι : Type} (x : ι → ℝ) (xs : List (ι × ℕ)) (ys : List ι)
    (mode : TestMode) (pre : List (Bool × Point)) (ps : List Point) (hi : pre.length = xs.length)
    (hp : ps.length = ys.length) :
    HullKey.acceptAnswers x (hullKeys xs ys mode) (pre ++ ps.map (fun p => (true,p))) = true ↔
      List.Forall₂ (fun i p => mode.accept (x i) p = true) ys ps := by
  induction xs generalizing pre with
  | nil =>
    obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by simpa using hi)
    simp only [hullKeys,List.map_nil,List.nil_append]
    induction ys generalizing ps with
    | nil => cases ps <;> simp_all [HullKey.acceptAnswers]
    | cons y ys ih =>
      cases ps with
      | nil => simp at hp
      | cons p ps =>
        simp only [List.length_cons,Nat.succ.injEq] at hp
        simp [HullKey.acceptAnswers,ih ps hp]
  | cons x' xs ih =>
    cases pre with
    | nil => simp at hi
    | cons p pre =>
      simp only [List.length_cons,Nat.succ.injEq] at hi
      simpa [hullKeys,HullKey.acceptAnswers] using ih pre hi

def hullBatchTree {C ι : Type} (P : ExtremeProgram C) (seed : ι) (fuel : ℕ) (ks : List (HullKey ι)) :
    AlgebraicTree ι := .compute (.binary .mul (.const 0) seed) (compileHull P fuel some P.initial (fun _ => none) ks)

theorem hullBatchTree_correct {C ι : Type} (P : ExtremeProgram C) (seed : ι) (fuel : ℕ)
    (ks : List (HullKey ι)) (x : ι → ℝ) {answers final cost}
    (batch : ExtremeBatch P P.empty (ks.map (HullKey.operation x)) answers final cost)
    (hc : cost ≤ fuel) :
    ∃ c ≤ fuel+11*ks.length+2, (hullBatchTree P seed fuel ks).run x = some (HullKey.acceptAnswers x ks answers,c) := by
  obtain ⟨c,hc',hr⟩ := compileHull_correct P fuel some P.initial (fun _ => none) ks
    (extend x 0) batch hc
  refine ⟨c+1,by omega,?_⟩
  simp only [hullBatchTree,AlgebraicTree.run,Instruction.eval,Operand.read,zero_mul]
  change ((compileHull P fuel some P.initial (fun _ => none) ks).run (extend x 0)).bind _ = _
  rw [hr]
  rfl

/-- Combined cost and correctness of sorting checks, fresh inserts, worst-case
positions of returned extreme points, and all their comparisons. -/
theorem hull_decision_tree {C ι : Type} {P : ExtremeProgram C} {rep}
    (hs : ExtremeSpec P rep) (seed : ι) (fuel : ℕ) (order : List ι)
    (xs : List (ι × ℕ)) (ys : List ι) (mode : TestMode) (W : Set (ι → ℝ))
    (hne : xs ≠ []) (fresh : ∀ x : ι → ℝ, (order.map x).Pairwise (· < ·) → (xs.map (insertedPoint x)).Nodup)
    (hsem : ∀ (x : ι → ℝ) ps, (order.map x).Pairwise (· < ·) →
      List.Forall₂ (fun d p => ValidAnswer (xs.map (insertedPoint x)).toFinset (.extreme d) (.extreme p))
        (ys.map (queryDirection x)) ps →
      (List.Forall₂ (fun i p => mode.accept (x i) p = true) ys ps ↔ x ∈ W))
    (hsort : ∀ x ∈ W, (order.map x).Pairwise (· < ·))
    (hbudget : ∀ (x : ι → ℝ) pre t c, (order.map x).Pairwise (· < ·) →
      ExtremeBatch P P.empty ((xs.map (insertedPoint x)).map insertOp ++ (ys.map (queryDirection x)).map extremeOp)
        pre t c → c ≤ fuel) :
    (checkOrder order (hullBatchTree P seed fuel (hullKeys xs ys mode))).DecidesWithin W
      (fuel+11*(xs.length+ys.length)+2+2*order.length+3) := by
  intro x
  have h : (order.map x).Pairwise (· < ·) ∧ x ∈ W ↔ x ∈ W := ⟨And.right,fun hw => ⟨hsort x hw,hw⟩⟩
  conv => enter [1,b,1,c,2,2]; rw [← h]
  apply checkOrder_run
  intro ho
  obtain ⟨pre,s,c,ins,hpre,hr⟩ := hs.run_inserts (xs.map (insertedPoint x)) hs.empty (fresh x ho) (by simp)
  simp only [Finset.empty_union] at hr
  have nonempty : (xs.map (insertedPoint x)).toFinset.Nonempty := by
    cases xs with
    | nil => contradiction
    | cons a as => exact ⟨insertedPoint x a,by simp⟩
  obtain ⟨ps,t,d,queries,hps⟩ := hs.run_queries (ys.map (queryDirection x)) hr nonempty (by
    intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact legal_extreme_direction _)
  have batch := ins.append queries
  have budget := hbudget x _ _ _ ho batch
  rw [← operation_hullKeys x xs ys mode] at batch
  obtain ⟨time,ht,hans⟩ := hullBatchTree_correct P seed fuel _ x batch budget
  refine ⟨_,time,hans,by simpa [hullKeys] using ht,?_⟩
  rw [accept_hullKeys _ _ _ _ _ _ (by simpa using hpre) (by simpa using hps.length_eq.symm)]
  exact hsem _ _ ho hps

end DCH.Lower

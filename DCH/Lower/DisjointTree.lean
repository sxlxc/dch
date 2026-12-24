module

public import DCH.Lower.Drive
public import Mathlib.Data.List.OfFn

/-! The order test and the complete trace from the empty membership structure
used in the disjoint-input reductions. -/

@[expose] public section

namespace DCH.Lower

open AlgebraicTree RealRAM

def batchKeys {ι : Type} (xs ys : List ι) : List (QueryKey ι) :=
  xs.map (fun a => ⟨false,a⟩) ++ ys.map (fun a => ⟨true,a⟩)

theorem realize_batchKeys {ι : Type} (x : ι → ℝ) (xs ys : List ι) :
    (batchKeys xs ys).map (QueryKey.realize x) =
      (xs.map x).map .insert ++ (ys.map x).map .member := by
  simp [batchKeys, Function.comp_def, QueryKey.realize]

theorem accepts_batchKeys {ι : Type} (xs ys : List ι) (bs ans : List Bool)
    (hi : bs.length = xs.length) (hq : ans.length = ys.length) :
    acceptsAnswers (batchKeys xs ys) (bs++ans) = true ↔ true ∉ ans := by
  induction xs generalizing bs with
  | nil =>
    have : bs = [] := List.length_eq_zero_iff.mp (by simpa using hi)
    subst bs
    simp only [batchKeys,List.map_nil,List.nil_append]
    induction ys generalizing ans with
    | nil => cases ans <;> simp_all [acceptsAnswers]
    | cons y ys ih =>
      cases ans with
      | nil => simp at hq
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hq
        cases b <;> simp [acceptsAnswers,ih bs hq]
  | cons x xs ih =>
    cases bs with
    | nil => simp at hi
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hi
      simpa [batchKeys,acceptsAnswers] using ih bs hi

/-- Introduce an actual zero-valued register for the empty machine; every
uninitialized register initially points to that same value. -/
def startBatchTree {C ι : Type} (P : MembershipProgram C) (seed : ι) (fuel : ℕ)
    (keys : List (QueryKey ι)) : AlgebraicTree ι :=
  .compute (.binary .mul (.const 0) seed) <|
    match keys with
    | [] => .leaf true
    | k::ks => compileBatch P fuel (k.entry P P.initial) some
        (Function.update (fun _ => none) P.argument (some k.index)) k.query ks

theorem startBatchTree_correct {C ι : Type} (P : MembershipProgram C) (seed : ι)
    (keys : List (QueryKey ι)) (fuel : ℕ) (x : ι → ℝ) {bs u c}
    (hm : MembershipBatch P P.empty (keys.map (QueryKey.realize x)) bs u c) (hc : c ≤ fuel) :
    ∃ t ≤ fuel+2, (startBatchTree P seed fuel keys).run x = some (acceptsAnswers keys bs,t) := by
  cases keys with
  | nil => cases hm; exact ⟨2,by omega,by simp [startBatchTree,AlgebraicTree.run,Instruction.eval,Operand.read,acceptsAnswers]⟩
  | cons k ks =>
    cases hm with
    | cons first rest =>
      let z := extend x 0
      let layout : ℕ → Option ι := Function.update (fun _ => none) P.argument (some k.index)
      have hreg : z ∘ layout = Function.update (fun _ => 0) P.argument (x k.index) := by
        funext i
        by_cases h : i = P.argument
        · subst i; simp [layout,z,extend]
        · simp [layout,z,extend,Function.update_of_ne h]
      have hf := first
      change Call _ (if (k.realize x).isQuery then _ else _,_) _ _ _ at hf
      rw [QueryKey.realize_query,QueryKey.realize_key] at hf
      change Call _ (k.entry P P.initial,Function.update (fun _ => 0) P.argument (x k.index)) _ _ _ at hf
      rw [←hreg] at hf
      obtain ⟨t,ht,hr⟩ := compileBatch_correct P fuel _ some _ _ ks z hf rest hc
      refine ⟨t+1,by omega,?_⟩
      simp only [startBatchTree,AlgebraicTree.run,Instruction.eval,Operand.read,zero_mul]
      change ((compileBatch P fuel (k.entry P P.initial) some layout k.query ks).run z).bind _ = _
      rw [hr]
      rfl

/-- Check adjacent inequalities before performing any query. A subtraction
followed by a binary positive test suffices for each adjacent pair. -/
def checkOrder {ι : Type} (ys : List ι) (rest : AlgebraicTree ι) : AlgebraicTree ι :=
  match ys with
  | [] | [_] => rest
  | a::b::ys => .compute (.binary .sub (.reg b) a) <|
      .branch .positive none
        ((checkOrder (b::ys) rest).rename some) (.leaf false)

theorem checkOrder_run {ι : Type} (ys : List ι) (t : AlgebraicTree ι)
    (x : ι → ℝ) (B : ℕ)
    (hr : (ys.map x).Pairwise (· < ·) → ∃ b c, t.run x = some (b,c) ∧ c ≤ B ∧ (b = true ↔ Q)) :
    ∃ b c, (checkOrder ys t).run x = some (b,c) ∧ c ≤ B+2*ys.length+3 ∧
      (b = true ↔ (ys.map x).Pairwise (· < ·) ∧ Q) := by
  match ys with
  | [] =>
    obtain ⟨b,c,hc,hh,he⟩ := hr (by simp)
    exact ⟨b,c,hc,by simpa using hh.trans (Nat.le_add_right _ 3),by simpa using he⟩
  | [a] =>
    obtain ⟨b,c,hc,hh,he⟩ := hr (by simp)
    exact ⟨b,c,hc,by simp; omega,by simpa using he⟩
  | a::b::ys =>
    by_cases hab : x a < x b
    · have hpair : ((a::b::ys).map x).Pairwise (· < ·) ↔ ((b::ys).map x).Pairwise (· < ·) := by
        simp [hab]
        exact fun h _ _ hx => hab.trans (h _ hx)
      obtain ⟨r,c,hc,hh,he⟩ := checkOrder_run (b::ys) t x B (fun h => hr (hpair.mpr h))
      refine ⟨r,c+2,?_,by simp at hh ⊢; omega,?_⟩
      · have hx : extend x (x b - x a) ∘ some = x := rfl
        simp [checkOrder,AlgebraicTree.run,Instruction.eval,Operand.read,Test.eval,extend,
          run_rename,sub_pos.mpr hab,hx,hc]
      · simpa only [hpair] using he
    · refine ⟨false,3,?_,by omega,?_⟩
      · simp [checkOrder,AlgebraicTree.run,Instruction.eval,Operand.read,Test.eval,extend,hab]
      · simp [hab]
termination_by ys.length

/-- Order-check y first, then insert xs and query ys in one computation.
Swapping the two call lists is valid for the unrestricted query lower bound. -/
def disjointOrderTree {C ι : Type} (P : MembershipProgram C) (seed : ι) (fuel : ℕ)
    (order xs ys : List ι) : AlgebraicTree ι :=
  checkOrder order (startBatchTree P seed fuel (batchKeys xs ys))

theorem disjointOrderTree_correct {C ι : Type} {P : MembershipProgram C} {kin rep}
    (spec : MembershipSpec P kin rep) (seed : ι) (fuel : ℕ) (order xs ys : List ι)
    (ready : ∀ x : ι → ℝ, (order.map x).Pairwise (· < ·) →
      (kin = true → (ys.map x).Pairwise (· ≤ ·)))
    (costBound : ∀ (x : ι → ℝ) bs s c, (order.map x).Pairwise (· < ·) →
        MembershipBatch P P.empty (((xs.map x).map .insert) ++ ((ys.map x).map .member)) bs s c →
        c ≤ fuel) :
    (disjointOrderTree P seed fuel order xs ys).DecidesWithin
      {x | (order.map x).Pairwise (· < ·) ∧ ∀ b ∈ ys.map x, b ∉ xs.map x}
      (fuel+2+2*order.length+3) := by
  intro x
  refine checkOrder_run order _ x (fuel+2) (fun horder => ?_)
  obtain ⟨pre,s,c,hbatch,hpre⟩ := spec.run_batch (xs.map x) (ys.map x) (ready x horder)
  have hc := costBound x _ s c horder hbatch
  rw [← realize_batchKeys] at hbatch
  obtain ⟨t,ht,hr⟩ := startBatchTree_correct P seed _ fuel x hbatch hc
  refine ⟨_,t,hr,ht,?_⟩
  rw [accepts_batchKeys xs ys pre _ (by simpa using hpre) (by simp [memberBits])]
  exact all_false_iff_disjoint _ _

def Xkeys (n k : ℕ) : List (Fin n ⊕ Fin k) := List.ofFn Sum.inl

def Ykeys (n k : ℕ) : List (Fin n ⊕ Fin k) := List.ofFn Sum.inr

@[simp] theorem length_Xkeys (n k : ℕ) : (Xkeys n k).length = n := by simp [Xkeys]
@[simp] theorem length_Ykeys (n k : ℕ) : (Ykeys n k).length = k := by simp [Ykeys]

theorem ordered_Ykeys {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) :
    ((Ykeys n k).map x).Pairwise (· < ·) ↔ StrictMono (x ∘ Sum.inr) := by
  simp only [Ykeys,List.map_ofFn,List.pairwise_ofFn]
  rfl

theorem input_iff_lists {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) :
    inputHomeomorph n k x ∈ DisjointInput n k ↔
      ((Ykeys n k).map x).Pairwise (· < ·) ∧
      ∀ b ∈ (Ykeys n k).map x, b ∉ (Xkeys n k).map x := by
  rw [ordered_Ykeys]
  change (_ ∧ _) ↔ _
  refine and_congr_right fun _ => ?_
  simp only [Xkeys,Ykeys,List.map_ofFn,List.mem_ofFn,not_exists]
  constructor
  · rintro h _ ⟨j,rfl⟩ i
    exact h i j
  · intro h i j
    exact h _ ⟨j,rfl⟩ i

theorem input_iff_swapped_lists {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) :
    inputHomeomorph n k x ∈ DisjointInput n k ↔
      ((Ykeys n k).map x).Pairwise (· < ·) ∧
      ∀ b ∈ (Xkeys n k).map x, b ∉ (Ykeys n k).map x := by
  rw [input_iff_lists]
  exact and_congr_right fun _ => ⟨fun h a ha b => h a b ha,fun h a ha b => h a b ha⟩

end DCH.Lower

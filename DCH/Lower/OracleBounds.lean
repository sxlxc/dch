module

public import DCH.Lower.OracleTree
public import DCH.Lower.HullBounds

/-! An insertion and query interface for the two Section 11 corollaries.
The two coordinates are RAM calling registers. A scalar call uses zero in
its second coordinate and a line insertion supplies slope and intercept. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open RealRAM AlgebraicTree

structure OracleInterface (A : Type) where
  input : A → Point
  valid : Finset A → ℝ → Bool × Point → Prop
  fresh : Bool
  kinetic : Bool

def scalarArg (a : ℝ) : Point := (a,0)

structure OracleSpec {A C : Type} [DecidableEq A] (O : OracleInterface A) (P : ExtremeProgram C)
    (rep : Config C → Finset A → Option ℝ → Prop) : Prop where
  empty : rep P.empty ∅ none
  insert : ∀ s S last, rep s S last → ∀ a, (O.fresh = true → a ∉ S) →
    ∃ b t c, Call P.code (P.start s (insertOp (O.input a))) b t c ∧ rep t (Insert.insert a S) last
  query : ∀ s S last, rep s S last → ∀ y, (O.kinetic = true → ∀ l ∈ last, l ≤ y) →
    ∃ b t c, Call P.code (P.start s (extremeOp (scalarArg y))) b t c ∧ rep t S (some y) ∧
      O.valid S y (b,P.result t)

def oracleOps {A : Type} (O : OracleInterface A) (xs : List A) (ys : List ℝ) :=
  xs.map (insertOp ∘ O.input) ++ ys.map (extremeOp ∘ scalarArg)

def OracleBudget {A C : Type} (O : OracleInterface A) (P : ExtremeProgram C) (I q : ℕ → ℝ) : Prop :=
  ∃ F : ℝ, 1 ≤ F ∧ ∀ xs ys, (O.fresh = true → xs.Nodup) →
    (O.kinetic = true → ys.Pairwise (· ≤ ·)) → ∀ ans v c,
    ExtremeBatch P P.empty (oracleOps O xs ys) ans v c →
      c ≤ F*(xs.length*I xs.length + ys.length*q xs.length)

theorem OracleSpec.batch {A C : Type} [DecidableEq A] {O : OracleInterface A} {P : ExtremeProgram C}
    {rep} (H : OracleSpec O P rep) (xs : List A) (ys : List ℝ) (hx : O.fresh = true → xs.Nodup)
    (hy : O.kinetic = true → ys.Pairwise (· ≤ ·)) :
    ∃ before after v c, ExtremeBatch P P.empty (oracleOps O xs ys) (before++after) v c ∧
      before.length = xs.length ∧ List.Forall₂ (O.valid xs.toFinset) ys after := by
  have ins (as : List A) (s S last) (hs : rep s S last) (hn : O.fresh = true → as.Nodup)
      (hf : O.fresh = true → ∀ a ∈ as, a ∉ S) :
      ∃ pre t c, ExtremeBatch P s (as.map (insertOp ∘ O.input)) pre t c ∧
        pre.length = as.length ∧ rep t (S ∪ as.toFinset) last := by
    induction as generalizing s S with
    | nil => exact ⟨[],s,0,.nil _,rfl,by simpa using hs⟩
    | cons a as ih =>
      obtain ⟨b,t,c,hc,ht⟩ := H.insert _ _ _ hs a (fun e => hf e a (by simp))
      obtain ⟨pre,v,d,rest,hlen,hr⟩ := ih _ _ ht (fun e => (List.nodup_cons.mp (hn e)).2) (by
        intro e x hmem
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun he => (List.nodup_cons.mp (hn e)).1 (he ▸ hmem),hf e x (by simp [hmem])⟩)
      exact ⟨_::pre,v,c+d,.cons hc rest,by simp [hlen],by simpa [Finset.union_insert] using hr⟩
  have ask (ys : List ℝ) (s S last) (hs : rep s S last) (hm : O.kinetic = true → ys.Pairwise (· ≤ ·))
      (hl : O.kinetic = true → ∀ y ∈ ys, ∀ l ∈ last, l ≤ y) :
      ∃ ans t c, ExtremeBatch P s (ys.map (extremeOp ∘ scalarArg)) ans t c ∧ List.Forall₂ (O.valid S) ys ans := by
    induction ys generalizing s last with
    | nil => exact ⟨[],s,0,.nil _,.nil⟩
    | cons y ys ih =>
      obtain ⟨b,t,c,hc,ht,hv⟩ := H.query _ _ _ hs y (fun e => hl e y (by simp))
      obtain ⟨ans,v,d,rest,valid⟩ := ih _ _ ht (fun e => (List.pairwise_cons.mp (hm e)).2) (by
        rintro e y' hmem l hl
        obtain rfl : y = l := Option.some.inj hl
        exact (List.pairwise_cons.mp (hm e)).1 _ hmem)
      exact ⟨_::ans,v,c+d,.cons hc rest,.cons hv valid⟩
  obtain ⟨pre,t,c,hi,hlen,ht⟩ := ins xs _ _ _ H.empty hx (by simp)
  rw [Finset.empty_union] at ht
  obtain ⟨ans,v,d,hq,hv⟩ := ask ys _ _ _ ht hy (by simp)
  exact ⟨pre,ans,v,c+d,hi.append hq,hlen,hv⟩

theorem OracleCall.accepts_split {α : Type} (x : α → ℝ) (ins ask : List (OracleCall α))
    (pre ans : List (Bool × Point)) (hi : pre.length = ins.length)
    (hp : ∀ k ∈ ins, ∀ b, k.check b = .always true) :
    accepts x (ins++ask) (pre++ans) = accepts x ask ans := by
  induction ins generalizing pre with
  | nil =>
    obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by simpa using hi)
    rfl
  | cons a as ih =>
    cases pre with
    | nil => simp at hi
    | cons t pre =>
      rcases t with ⟨b,p⟩
      simp only [List.length_cons,Nat.succ.injEq] at hi
      simpa [accepts,hp a (by simp),OracleTest.accept] using
        ih pre hi (fun k hk => hp k (by simp [hk]))

theorem OracleCall.accepts_iff {α : Type} (x : α → ℝ) (ks : List (OracleCall α))
    (ans : List (Bool × Point)) :
    accepts x ks ans = true ↔
      List.Forall₂ (fun k (a : Bool × Point) => (k.check a.1).accept (resultVars x a.2.1 a.2.2) = true) ks ans := by
  induction ks generalizing ans with
  | nil => cases ans <;> simp [accepts]
  | cons k ks ih =>
    cases ans with
    | nil => simp [accepts]
    | cons a ans => simp [accepts,ih]

theorem oracle_depth {A C : Type} [DecidableEq A] {O : OracleInterface A} {P : ExtremeProgram C} {rep}
    (H : OracleSpec O P rep) {I q : ℕ → ℝ} {F : ℝ}
    (hb : ∀ xs ys, (O.fresh = true → xs.Nodup) → (O.kinetic = true → ys.Pairwise (· ≤ ·)) →
      ∀ ans v c, ExtremeBatch P P.empty (oracleOps O xs ys) ans v c →
        c ≤ F*(xs.length*I xs.length + ys.length*q xs.length))
    {n k : ℕ} (hk : 10 ≤ k) (W : Set (Input n k))
    (hW : W ⊆ DisjointInput n k) (hw : ∀ g, gapWitness g ∈ W)
    (ins ask : List (OracleCall (Fin n ⊕ Fin k))) (K : ℕ)
    (hcost : ((ins++ask).map OracleCall.cost).sum ≤ K)
    (prepare : ∀ x : Fin n ⊕ Fin k → ℝ, ((Ykeys n k).map x).Pairwise (· < ·) →
      ∃ (xs : List A) (ys : List ℝ), xs.length = ins.length ∧ ys.length = ask.length ∧
      (O.fresh = true → xs.Nodup) ∧ (O.kinetic = true → ys.Pairwise (· ≤ ·)) ∧
      (ins++ask).map (OracleCall.operation x) = oracleOps O xs ys ∧
      ∀ pre ans, pre.length = xs.length → List.Forall₂ (O.valid xs.toFinset) ys ans →
        (OracleCall.accepts x (ins++ask) (pre++ans) = true ↔ inputHomeomorph n k x ∈ W)) :
    n * Real.logb 2 k / 57 ≤ (⌊F*(ins.length*I ins.length + ask.length*q ins.length)⌋₊:ℕ) +
      (K:ℝ)+2+2*k+3 := by
  let seed : Fin n ⊕ Fin k := .inr ⟨0,by omega⟩
  let fuel := ⌊F*(ins.length*I ins.length + ask.length*q ins.length)⌋₊
  let t := startOracleTree P seed fuel (ins++ask)
  have ht : (checkOrder (Ykeys n k) t).DecidesWithin ((inputHomeomorph n k) ⁻¹' W)
      (fuel+K+2+2*(Ykeys n k).length+3) := by
    intro x
    have he : ((Ykeys n k).map x).Pairwise (· < ·) ∧ inputHomeomorph n k x ∈ W ↔
        inputHomeomorph n k x ∈ W := ⟨And.right,fun h => ⟨(ordered_Ykeys x).2 (hW h).1,h⟩⟩
    change ∃ b c, _ ∧ _ ∧ (b = true ↔ inputHomeomorph n k x ∈ W)
    conv => enter [1,b,1,c,2,2]; rw [← he]
    apply checkOrder_run
    intro ho
    obtain ⟨xs,ys,hi,hq,hx,hy,hops,hsem⟩ := prepare x ho
    obtain ⟨pre,ans,v,c,batch,hpre,hans⟩ := H.batch xs ys hx hy
    have hcf : c ≤ fuel := Nat.le_floor (by simpa [hi,hq] using hb xs ys hx hy _ _ _ batch)
    rw [←hops] at batch
    obtain ⟨a,ha,hr⟩ := startOracleTree_correct P seed fuel _ x batch hcf
    exact ⟨_,a,hr,by omega,hsem _ _ hpre hans⟩
  simpa [fuel] using height_of_gap_witnesses hk W hW hw _ ht

theorem oracle_cost_map {α β : Type} (ks : List α) (f : α → OracleCall β) (K : ℕ)
    (h : ∀ a, (f a).cost ≤ K) : ((ks.map f).map OracleCall.cost).sum ≤ K * ks.length := by
  induction ks with
  | nil => simp
  | cons a ks ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]; have := h a; omega

/-- Extract the insertion trade-off from a decision tree with uniform
linear reduction overhead for each auxiliary operation. -/
theorem oracle_insert_cost {I q : ℕ → ℝ} {F : ℝ} (overhead : ℕ) (hF : 1 ≤ F) (hi : ∀ n, 1 ≤ I n)
    (hq : ∀ n, 1 ≤ q n) (hd : ∀ n k : ℕ, 10 ≤ k → k ≤ n →
      n * Real.logb 2 k / 57 ≤ (⌊F*(n*I n + k*q n)⌋₊:ℕ) + overhead*(n+k:ℝ)+2+2*k+3) :
    ∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A * I n := by
  have hO : (0:ℝ) ≤ overhead := Nat.cast_nonneg _
  refine ⟨229*(F+overhead+8),by linarith,fun n hn => ?_⟩
  apply insert_of_mixed_budget hn (hi n) (hq n) (show 1 ≤ F+overhead+8 by linarith)
  intro k hk hkn
  have hlim := hd n k hk hkn
  have hnR : (0:ℝ) ≤ n := by positivity
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hiR : 0 ≤ (n:ℝ)*I n := mul_nonneg hnR (by linarith [hi n])
  have hqR : 0 ≤ (k:ℝ)*q n := mul_nonneg (by positivity) (by linarith [hq n])
  have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ F) (add_nonneg hiR hqR))
  nlinarith [mul_nonneg (show 0 ≤ F by linarith) (show 0 ≤ (n:ℝ)+k by positivity),
    mul_nonneg hO (add_nonneg hiR hqR)]

theorem oracle_query_cost {I q : ℕ → ℝ} {F : ℝ} (overhead : ℕ) (hF : 1 ≤ F) (hi : ∀ n, 1 ≤ I n)
    (hq : ∀ n, 1 ≤ q n) (hd : ∀ n k : ℕ, 10 ≤ k → k ≤ n →
      n * Real.logb 2 k / 57 ≤ (⌊F*(k*I k + n*q k)⌋₊:ℕ) + overhead*(k+n:ℝ)+2+2*k+3) :
    ∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k := by
  have hO : (0:ℝ) ≤ overhead := Nat.cast_nonneg _
  refine ⟨57*(F+overhead),by linarith,fun k hk => ?_⟩
  have hres := query_of_mixed_budget (k := k) ((F+overhead)*q k) (F*(k*I k)+(overhead+2)*k+5) (by
    intro n hn
    have hlim := hd n k hk hn
    have hpre : 0 ≤ (k:ℝ)*I k := mul_nonneg (Nat.cast_nonneg _) (by linarith [hi k])
    have hqueries : (n:ℝ) ≤ n*q k := by
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ q k-1 by linarith [hq k])]
    have hfloor := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ F)
      (add_nonneg hpre ((Nat.cast_nonneg n).trans hqueries)))
    nlinarith [mul_le_mul_of_nonneg_left hqueries hO])
  linarith

end DCH.Lower

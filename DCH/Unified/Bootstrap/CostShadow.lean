module

public import DCH.Unified.Bootstrap.Cabinet
public import DCH.Parametric.CompactCredit
public import DCH.Parametric.SymbolicSpace
import Mathlib.Tactic

/-! Two foundational building blocks for the polymorphic bootstrap:
1. `costHeap D`: a proof-only `VerticalHeap` whose operation times literally equal
   the RHS budgets of `PhysSecondary` (`logBudget (n+1)` on insert,
   `D n + logBudget (n+1) + 1` on delete, `1 + n` space), together with
   `SymbolicTrace.transfer_costHeap` and `costHeap_exec_bound` (reusing
   `SymbolicTrace.compact_epoch` to bound all physical secondary work across an
   epoch in one stroke).
2. `mergeSort12`: a zero-allocation (`peak = s.size`) in-place bottom-up
   linked-list merge sort at `F = 12` ordering packet cells by `toLex`, plus
   uniqueness showing its output matches `SecondaryStore.collect` literally. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.CostShadow
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Outer.Catalog Envelope
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Cslib.Algorithms.Lean
open scoped Classical

/-! ### 1. Proof-Only `costHeap D` and `SymbolicTrace` Transfer -/

def costDel (D : ℕ → ℕ) (n : ℕ) : ℕ := D n + logBudget (n + 1)

theorem costDel_mono {D : ℕ → ℕ} (mon : Monotone D) : Monotone (costDel D) :=
  fun _ _ h => Nat.add_le_add (mon h) (Rebuild.logBudget_mono (Nat.add_le_add_right h 1))

theorem exists_verticalAnswer (S : Finset Point) (x : ℝ) :
    ∃ a, VerticalAnswer S x a := by
  by_cases h : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun q => dual q x) h
    exact ⟨some p, hp, fun q hq => hmin q hq⟩
  · exact ⟨none, Finset.not_nonempty_iff_eq_empty.mp h⟩

def costHeap (D : ℕ → ℕ) : VerticalHeap (Finset Point × ℕ) (costDel D) where
  rep s B n := s.1 = B ∧ s.2 = n
  empty := (∅, 0)
  insert s p := ⟨(Insert.insert p s.1, s.2 + 1), logBudget (s.2 + 1)⟩
  delete s p := ⟨(s.1.erase p, s.2), D s.2 + logBudget (s.2 + 1) + 1⟩
  vertical s x := ⟨Classical.choose (exists_verticalAnswer s.1 x), 0⟩
  potential _ := 0
  space s := 1 + s.2
  factor := 2
  empty_rep := ⟨rfl, rfl⟩
  empty_credit := rfl
  space_bound := by rintro s B n ⟨rfl, rfl⟩; omega
  insert_ok := by
    rintro s B n ⟨rfl, rfl⟩ a _
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    show logBudget (s.2 + 1) + 0 ≤ 0 + 2 * logBudget (s.2 + 1)
    omega
  delete_ok := by
    rintro s B n ⟨rfl, rfl⟩ a _
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    show D s.2 + logBudget (s.2 + 1) + 1 + 0 ≤ 0 + 2 * (costDel D s.2 + 1)
    dsimp [costDel]; omega
  vertical_ok := by
    rintro s B n ⟨rfl, rfl⟩ x
    exact ⟨Classical.choose_spec (exists_verticalAnswer s.1 x), Nat.zero_le _⟩

theorem load_costHeap_time (D : ℕ → ℕ) (s : Finset Point × ℕ) (xs : List Point) :
    (SecondaryStore.load (costHeap D) s xs).time =
      1 + (List.range xs.length).foldl (fun acc k => acc + logBudget (s.2 + k + 1) + 1) 0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [SecondaryStore.load, List.length_cons]
    have hret : ((costHeap D).insert s p).ret = (Insert.insert p s.1, s.2 + 1) := rfl
    have htm : ((costHeap D).insert s p).time = logBudget (s.2 + 1) := rfl
    rw [hret, htm, ih (Insert.insert p s.1, s.2 + 1)]
    have hfold : ∀ (n a : ℕ),
        (List.range (n + 1)).foldl (fun acc k => acc + logBudget (s.2 + k + 1) + 1) a =
        (List.range n).foldl (fun acc k => acc + logBudget (s.2 + 1 + k + 1) + 1)
          (a + logBudget (s.2 + 1) + 1) := by
      intro n a
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero]
      congr 1; funext acc k; congr 1; congr 1; congr 1; rw [Nat.succ_eq_add_one]; omega
    have hshift : ∀ (l : List ℕ) (c d : ℕ),
        l.foldl (fun acc k => acc + logBudget (s.2 + 1 + k + 1) + 1) (c + d) =
        c + l.foldl (fun acc k => acc + logBudget (s.2 + 1 + k + 1) + 1) d := by
      intro l
      induction l with
      | nil => intro c d; rfl
      | cons x l ih' =>
        intro c d
        simp only [List.foldl_cons]
        have heq : c + d + logBudget (s.2 + 1 + x + 1) + 1 =
            c + (d + logBudget (s.2 + 1 + x + 1) + 1) := by omega
        rw [heq, ih']
    rw [hfold ps.length 0]
    have h0 := hshift (List.range ps.length) (logBudget (s.2 + 1) + 1) 0
    simp only [Nat.zero_add, Nat.add_zero] at h0 ⊢
    rw [h0]; omega

private theorem foldl_range_ge (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

theorem load_costHeap_ge (D : ℕ → ℕ) (xs : List Point) :
    xs.length + 1 ≤ (SecondaryStore.load (costHeap D) (costHeap D).empty xs).time ∧
    xs.length * logBudget xs.length ≤
      2 * (SecondaryStore.load (costHeap D) (costHeap D).empty xs).time := by
  have htime := load_costHeap_time D (costHeap D).empty xs
  have hempty : (costHeap D).empty = (∅, 0) := rfl
  have hsum : (List.range xs.length).foldl (fun acc k => acc + logBudget (0 + k + 1) + 1) 0 =
      ∑ k ∈ Finset.range xs.length, (logBudget (k + 1) + 1) := by
    have := foldl_range_ge xs.length (fun k => logBudget (k + 1) + 1)
    simpa [Nat.add_assoc] using this
  rw [hempty] at htime
  rw [hsum] at htime
  set m := xs.length
  constructor
  · have h1 : m ≤ ∑ k ∈ Finset.range m, (logBudget (k + 1) + 1) := by
      calc m = ∑ _k ∈ Finset.range m, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range m, (logBudget (k + 1) + 1) :=
          Finset.sum_le_sum (fun _ _ => by omega)
    rw [hempty]; omega
  · rw [hempty, htime]
    let h := m / 2
    have hsub : Finset.Ico h m ⊆ Finset.range m := by
      intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact hk.2
    have hlow : ∀ k ∈ Finset.Ico h m, logBudget m ≤ logBudget (k + 1) + 1 := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      exact Rebuild.logBudget_twice (by omega)
    have hge : (m - h) * logBudget m ≤ ∑ k ∈ Finset.range m, (logBudget (k + 1) + 1) := by
      calc (m - h) * logBudget m
          = ∑ _k ∈ Finset.Ico h m, logBudget m := by simp
        _ ≤ ∑ k ∈ Finset.Ico h m, (logBudget (k + 1) + 1) := Finset.sum_le_sum hlow
        _ ≤ ∑ k ∈ Finset.range m, (logBudget (k + 1) + 1) :=
          Finset.sum_le_sum_of_subset hsub
    have hhalf : m ≤ 2 * (m - h) := by omega
    calc m * logBudget m ≤ (2 * (m - h)) * logBudget m := Nat.mul_le_mul_right _ hhalf
      _ = 2 * ((m - h) * logBudget m) := by ring
      _ ≤ 2 * (1 + ∑ k ∈ Finset.range m, (logBudget (k + 1) + 1)) := by omega

theorem costHeap_sq_bound (D : ℕ → ℕ) {j : ℕ} (big : 256 ≤ j) :
    (costDel D (j ^ 4)) ^ 2 ≤ 2 * (D (j ^ 4)) ^ 2 + 400 * (j + 1) := by
  have hlog : logBudget (j ^ 4 + 1) ≤ 9 * Nat.log 2 j + 2 := by
    have h1 : logBudget (j ^ 4) ≤ 9 * degreeLog j := (epoch_logs (n := 0) big (Nat.zero_le _)).2.2.2
    have h2 : logBudget (j ^ 4 + 1) ≤ logBudget (j ^ 4) + 1 :=
      Rebuild.logBudget_twice (by omega)
    have h3 : degreeLog j ≤ Nat.log 2 j := Nat.sub_le ..
    omega
  have hpow : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h4 : k = 3
      · subst h4; decide
      · have ih' := ih (by omega)
        have hlin : 2 * k + 1 ≤ k * k := by nlinarith
        have : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
        rw [this, pow_succ]; omega
  have hlog4 : 4 ≤ Nat.log 2 j :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hsq_log : Nat.log 2 j * Nat.log 2 j ≤ j :=
    (hpow _ hlog4).trans (Nat.pow_log_le_self 2 (by omega))
  have hlog_le : Nat.log 2 j ≤ j := Nat.log_le_self 2 j
  have hLsq : (logBudget (j ^ 4 + 1)) ^ 2 ≤ 200 * (j + 1) := by
    have hsq1 : (logBudget (j ^ 4 + 1)) ^ 2 ≤ (9 * Nat.log 2 j + 2) ^ 2 :=
      Nat.pow_le_pow_left hlog 2
    nlinarith only [hsq1, hsq_log, hlog_le]
  have hab : ∀ a b : ℕ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b
    have : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
      rcases le_total a b with h | h
      · have : (b - a) * (b - a) ≥ 0 := Nat.zero_le _
        zify [h] at this ⊢; nlinarith
      · have : (a - b) * (a - b) ≥ 0 := Nat.zero_le _
        zify [h] at this ⊢; nlinarith
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
      _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by omega
  have := hab (D (j ^ 4)) (logBudget (j ^ 4 + 1))
  unfold costDel
  omega

/-! ### 2. Structural Shadow Map `V → Finset Point × ℕ` -/

def shadowStore {V : Type} (s : SecondaryStore.State V) :
    SecondaryStore.State (Finset Point × ℕ) :=
  ⟨(Columns.Dictionary.contents s.members, s.epoch.history), s.members, s.epoch⟩

def shadowDB {V : Type} (db : BucketMemory.State V) :
    BucketMemory.State (Finset Point × ℕ) :=
  ⟨db.links, fun u => shadowStore (db.heaps u)⟩

def shadowMutable {V : Type} (m : Sentinels.Symbolic.Mutable V) :
    Sentinels.Symbolic.Mutable (Finset Point × ℕ) :=
  ⟨m.tree, shadowDB m.db, m.bounds⟩

theorem shadowStore_empty {V D} (hp : VerticalHeap V D) :
    shadowStore (SecondaryStore.empty hp) = SecondaryStore.empty (costHeap D) := by
  simp [shadowStore, SecondaryStore.empty, costHeap, Columns.Dictionary.contents]

theorem shadowStore_insert {V D} (hp : VerticalHeap V D) (s : SecondaryStore.State V)
    (wf : s.members.WF compare) (p : Point) :
    shadowStore (SecondaryStore.insert hp s p).ret =
      (SecondaryStore.insert (costHeap D) (shadowStore s) p).ret := by
  have h : Columns.Dictionary.contents (Columns.Tree.insert compare (toLex p) s.members).1 =
      Insert.insert p (Columns.Dictionary.contents s.members) :=
    (Columns.Dictionary.insert_correct s.members wf p).2.1
  simp only [shadowStore, SecondaryStore.insert, Rebuild.Epoch.insert]
  congr 1; exact Prod.ext h rfl

theorem shadowStore_put {V D} (hp : VerticalHeap V D) (s : SecondaryStore.State V)
    (wf : s.members.WF compare) (p : Point) :
    shadowStore (SecondaryStore.put hp s p).ret =
      (SecondaryStore.put (costHeap D) (shadowStore s) p).ret := by
  by_cases h : (SecondaryStore.lookup (toLex p) s.members).ret.isSome
  · simp [SecondaryStore.put, shadowStore, h]
  · simp only [SecondaryStore.put, shadowStore, h, Bool.false_eq_true, ↓reduceIte]
    exact shadowStore_insert hp s wf p

theorem shadowStore_load {D : ℕ → ℕ} (s : Finset Point × ℕ) (xs : List Point) :
    (SecondaryStore.load (costHeap D) s xs).ret = (s.1 ∪ xs.toFinset, s.2 + xs.length) := by
  induction xs generalizing s with
  | nil => simp [SecondaryStore.load]
  | cons p ps ih =>
    simp only [SecondaryStore.load, List.toFinset_cons, List.length_cons]
    have hret : ((costHeap D).insert s p).ret = (Insert.insert p s.1, s.2 + 1) := rfl
    rw [hret, ih (Insert.insert p s.1, s.2 + 1)]
    ext <;> [simp [Finset.union_insert]; omega]

theorem shadowStore_erase {V D} (hp : VerticalHeap V D) (s : SecondaryStore.State V)
    (vs : s.Valid hp) (p : Point) (mem : p ∈ Columns.Dictionary.contents s.members) :
    shadowStore (SecondaryStore.erase hp s p).ret =
      (SecondaryStore.erase (costHeap D) (shadowStore s) p).ret := by
  obtain ⟨wf, hcard, _⟩ := vs
  obtain ⟨wf', hcont, _⟩ := Columns.Dictionary.erase_correct s.members wf p
  change (Columns.Tree.erase (compare (toLex p)) s.members).1.WF compare at wf'
  change Columns.Dictionary.contents (Columns.Tree.erase (compare (toLex p)) s.members).1 =
    (Columns.Dictionary.contents s.members).erase p at hcont
  by_cases hdue : s.epoch.rebuildDue
  · simp only [SecondaryStore.erase, shadowStore, hdue, ↓reduceIte]
    have hload := shadowStore_load (D := D) (costHeap D).empty
      (SecondaryStore.collect (Columns.Tree.erase (compare (toLex p)) s.members).1 []).ret
    have hspec := (SecondaryStore.collect_spec (Columns.Tree.erase (compare (toLex p)) s.members).1 []).1
    have htoFin : (SecondaryStore.collect (Columns.Tree.erase (compare (toLex p)) s.members).1 []).ret.toFinset =
        Columns.Dictionary.contents (Columns.Tree.erase (compare (toLex p)) s.members).1 := by
      ext q; simp [hspec, Columns.Dictionary.contents]
    have hlen : (SecondaryStore.collect (Columns.Tree.erase (compare (toLex p)) s.members).1 []).ret.length =
        s.epoch.live - 1 := by
      rw [hspec, List.append_nil, List.length_map, ← RBTree.RBNode.size_eq,
        Columns.Dictionary.size_eq_card _ wf', hcont, Finset.card_erase_of_mem mem, hcard]
    have hempty : (costHeap D).empty = (∅, 0) := rfl
    rw [hload, hempty, Finset.empty_union, Nat.zero_add, htoFin, hlen]
    simp [Rebuild.Epoch.delete, hdue]
  · simp only [SecondaryStore.erase, shadowStore, hdue, ↓reduceIte]
    have hdel : ((costHeap D).delete (Columns.Dictionary.contents s.members, s.epoch.history) p).ret =
        ((Columns.Dictionary.contents s.members).erase p, s.epoch.history) := rfl
    rw [hdel]
    congr 1; exact Prod.ext hcont (by simp [Rebuild.Epoch.delete, hdue])

theorem shadowDB_valid {V D} {hp : VerticalHeap V D} {point : ℕ → Point}
    {db : BucketMemory.State V} (v : BucketMemory.Valid hp point db) :
    BucketMemory.Valid (costHeap D) point (shadowDB db) := by
  refine ⟨v.1, fun u => ?_, fun p u => v.2.2 p u⟩
  obtain ⟨wf, hc, _⟩ := v.2.1 u
  exact ⟨wf, hc, ⟨rfl, rfl⟩⟩

theorem SymbolicTrace.transfer_costHeap
    {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
    {φ : σ → ℕ} {C : ℕ} {H : Type} {DA : ℕ → ℕ} {V : Type} {D : ℕ → ℕ}
    {hs : Merger.Spec ops rep φ C} {A : Instance H DA} {hp : VerticalHeap V D}
    {point : ℕ → Point} {tag : Point → ℕ} {j : ℕ}
    {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    ∃ (s' : Dynamic hs A (costHeap D) point tag j) (idx' : Sentinels.Symbolic.Mutable (Finset Point × ℕ))
      (w' elapsed' : ℕ),
      s'.outer = s.outer ∧
      SymbolicTrace s' idx' ps d sc cs w' elapsed' prim := by
  induction r with
  | start base =>
    exact ⟨Dynamic.empty hs A (costHeap D) point tag j base,
      Sentinels.Symbolic.empty (costHeap D), 0, 0, rfl, .start base⟩
  | @add s idx ps d sc cs w elapsed prim prior p big room fresh tk ih =>
    obtain ⟨s', idx', w', elapsed', houter, tr'⟩ := ih
    have heq : s'.outer = s.outer := houter
    cases s with | mk f t ok safe =>
    cases s' with | mk f' t' ok' safe' =>
    dsimp only at heq; subst heq
    exact ⟨_, _, _, _, rfl, tr'.add p big room fresh tk⟩
  | @erase s idx ps d sc cs w elapsed prim prior i c loc live big mon ih =>
    obtain ⟨s', idx', w', elapsed', houter, tr'⟩ := ih
    have heq : s'.outer = s.outer := houter
    cases s with | mk f t ok safe =>
    cases s' with | mk f' t' ok' safe' =>
    dsimp only at heq; subst heq
    exact ⟨_, _, _, _, rfl, tr'.erase i c loc live big mon⟩

theorem costHeap_exec_bound
    {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
    {φ : σ → ℕ} {C : ℕ} {V : Type} {D : ℕ → ℕ}
    {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V D}
    {point : ℕ → Point} {tag : Point → ℕ} {j : ℕ}
    {s : Dynamic.Local hs hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256 ≤ j) (mon : Monotone D) :
    (ExecSymbolic (costHeap D) point tag j (Sentinels.Symbolic.empty (costHeap D)) sc).time ≤
      2 * symbolicFee hs (costHeap D) *
        ((ps.length + 4 * j ^ 3) * j + d * (D (j ^ 4)) ^ 2 + 400 * d * (j + 1)) := by
  obtain ⟨s', idx', w', elapsed', houter, tr'⟩ := SymbolicTrace.transfer_costHeap r
  have hcomp := tr'.compact_epoch big (costDel_mono mon)
  have hge : (ExecSymbolic (costHeap D) point tag j (Sentinels.Symbolic.empty (costHeap D)) sc).time ≤ w' := by
    clear hcomp houter r mon big
    induction tr' with
    | start => exact le_rfl
    | @add s1 idx1 ps1 d1 sc1 cs1 w1 e1 p1 prev1 p1_ big1 room1 fresh1 tk1 ih1 =>
      have happ := (symbolic_append (costHeap D) point tag j (Sentinels.Symbolic.empty (costHeap D))
        sc1 ((s1.outer.add p1_ big1 room1 fresh1).data.symbolic tag)).2
      rw [prev1.index] at happ
      change (ExecSymbolic (costHeap D) point tag j _ (sc1 ++ _)).time ≤
        w1 + ((s1.outer.store.add hs (degree j) (rankBudget j) p1_).time +
          (((s1.outer.add p1_ big1 room1 fresh1).data.emit tag).time +
            (ExecSymbolic (costHeap D) point tag j idx1
              ((s1.outer.add p1_ big1 room1 fresh1).data.emit tag).ret).time + 1))
      rw [happ, ((s1.outer.add p1_ big1 room1 fresh1).data.emit_ok tag).1]
      omega
    | @erase s1 idx1 ps1 d1 sc1 cs1 w1 e1 p1 prev1 i1 c1 loc1 live1 big1 mon1 ih1 =>
      have happ := (symbolic_append (costHeap D) point tag j (Sentinels.Symbolic.empty (costHeap D))
        sc1 ((s1.outer.erase i1 c1 loc1 live1 big1 mon1).data.symbolic tag)).2
      rw [prev1.index] at happ
      change (ExecSymbolic (costHeap D) point tag j _ (sc1 ++ _)).time ≤
        w1 + ((s1.outer.store.remove hs (rankBudget j) s1.outer.epoch.valid.2.2 i1).time +
          (((s1.outer.erase i1 c1 loc1 live1 big1 mon1).data.emit tag).time +
            (ExecSymbolic (costHeap D) point tag j idx1
              ((s1.outer.erase i1 c1 loc1 live1 big1 mon1).data.emit tag).ret).time + 1))
      rw [happ, ((s1.outer.erase i1 c1 loc1 live1 big1 mon1).data.emit_ok tag).1]
      omega
  have hsq := costHeap_sq_bound D big
  have hdmul : d * (costDel D (j ^ 4)) ^ 2 ≤ 2 * (d * (D (j ^ 4)) ^ 2) + 400 * d * (j + 1) := by
    have := Nat.mul_le_mul_left d hsq
    nlinarith
  have htot : (ps.length + 4 * j ^ 3) * j + d * (costDel D (j ^ 4)) ^ 2 ≤
      2 * ((ps.length + 4 * j ^ 3) * j + d * (D (j ^ 4)) ^ 2 + 400 * d * (j + 1)) := by
    omega
  calc (ExecSymbolic (costHeap D) point tag j (Sentinels.Symbolic.empty (costHeap D)) sc).time
      ≤ w' := hge
    _ ≤ symbolicFee hs (costHeap D) * ((ps.length + 4 * j ^ 3) * j + d * (costDel D (j ^ 4)) ^ 2) := hcomp
    _ ≤ symbolicFee hs (costHeap D) *
          (2 * ((ps.length + 4 * j ^ 3) * j + d * (D (j ^ 4)) ^ 2 + 400 * d * (j + 1))) :=
        Nat.mul_le_mul_left _ htot
    _ = 2 * symbolicFee hs (costHeap D) *
          ((ps.length + 4 * j ^ 3) * j + d * (D (j ^ 4)) ^ 2 + 400 * d * (j + 1)) := by ring

/-! ### 3. Uniqueness of Strictly `toLex`-Sorted Point Lists -/

def ptLE (p q : Point) : Prop := toLex p ≤ toLex q
def ptLT (p q : Point) : Prop := toLex p < toLex q

theorem ptLE_iff (p q : Point) : ptLE p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
  simp [ptLE, Prod.Lex.le_iff]

theorem ptLE_total (p q : Point) : ptLE p q ∨ ptLE q p := le_total (toLex p) (toLex q)

theorem ptLE_trans {p q r : Point} (h1 : ptLE p q) (h2 : ptLE q r) : ptLE p r :=
  le_trans h1 h2

theorem ptLT_of_le_of_ne {p q : Point} (hle : ptLE p q) (hne : p ≠ q) : ptLT p q :=
  lt_of_le_of_ne hle (fun eq => hne (toLex.injective eq))

theorem sorted_eq_collect (t : Columns.Dictionary.Store) (wf : t.WF compare)
    (xs : List Point) (nd : xs.Nodup)
    (hfin : xs.toFinset = Columns.Dictionary.contents t)
    (hsort : xs.Pairwise ptLE) :
    xs = (SecondaryStore.collect t []).ret := by
  have hcol : (SecondaryStore.collect t []).ret = t.toList.map ofLex := by
    simpa using (SecondaryStore.collect_spec t []).1
  have hcol_pw : ((SecondaryStore.collect t []).ret).Pairwise ptLT := by
    rw [hcol, List.pairwise_map]
    exact wf.out.1.toList_sorted.imp (fun {a b} h => by
      simpa [ptLT] using compare_lt_iff_lt.mp h.1)
  have hcol_nd : (SecondaryStore.collect t []).ret.Nodup :=
    hcol_pw.imp (fun h => h.ne)
  have hcol_fin : (SecondaryStore.collect t []).ret.toFinset = Columns.Dictionary.contents t := by
    ext q; simp [hcol, Columns.Dictionary.contents]
  have hperm : xs.Perm (SecondaryStore.collect t []).ret := by
    rw [List.perm_ext_iff_of_nodup nd hcol_nd]
    intro p
    rw [← List.mem_toFinset, ← List.mem_toFinset, hfin, hcol_fin]
  have hlt1 : xs.Pairwise ptLT := by
    clear hperm hcol_pw hcol_nd hcol_fin hfin hcol
    induction xs with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨ha, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hsort
      exact List.pairwise_cons.mpr
        ⟨fun b hb => ptLT_of_le_of_ne (h1 b hb) (fun eq => ha (eq ▸ hb)), ih nd' h2⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hlt1 hcol_pw

/-! ### 4. Zero-Allocation In-Place Bottom-Up Linked-List Merge Sort at `F = 12` -/

abbrev SortMem := Store 16 12
abbrev SortCode := Script 16 12

/-- A singly-linked packet list of 12-field cells:
- `cell[0] = .ptr (desc cell)` where `desc cell` stores `(pt cell).1` in field `4` and
  `(pt cell).2` in field `5`
- `cell[1] = next cell` (`.ptr next` or `.nil`). -/
def CellAt (h : Rows 12) (desc : ℕ → ℕ) (pt : ℕ → Point) (c : ℕ) (next : Word) : Prop :=
  (∃ row, h.lookup c = some row ∧ row 0 = .ptr (desc c) ∧ row 1 = next) ∧
  (∃ dRow, h.lookup (desc c) = some dRow ∧
    dRow 4 = .scalar (pt c).1 ∧ dRow 5 = .scalar (pt c).2)

def ListAt (h : Rows 12) (desc : ℕ → ℕ) (pt : ℕ → Point) : Word → List ℕ → Prop
  | w, [] => w = .nil
  | w, c :: cs =>
    w = .ptr c ∧ CellAt h desc pt c (Arena.front cs .nil) ∧ ListAt h desc pt (Arena.front cs .nil) cs

/-- Heap equivalence modulo modifying ONLY field `1` of addresses in `S`. -/
def OnlyField1 (h1 h2 : Rows 12) (S : Finset ℕ) : Prop :=
  h2.keys = h1.keys ∧
  (∀ i, i ∉ S → h2.lookup i = h1.lookup i) ∧
  (∀ i row1, h1.lookup i = some row1 →
    ∃ row2, h2.lookup i = some row2 ∧ ∀ f : Fin 12, f ≠ 1 → row2 f = row1 f)

theorem OnlyField1.refl (h : Rows 12) (S : Finset ℕ) : OnlyField1 h h S :=
  ⟨rfl, fun _ _ => rfl, fun _ row rd => ⟨row, rd, fun _ _ => rfl⟩⟩

theorem OnlyField1.trans {h1 h2 h3 : Rows 12} {S : Finset ℕ}
    (a : OnlyField1 h1 h2 S) (b : OnlyField1 h2 h3 S) : OnlyField1 h1 h3 S := by
  refine ⟨b.1.trans a.1, fun i hi => (b.2.1 i hi).trans (a.2.1 i hi), fun i r1 rd1 => ?_⟩
  obtain ⟨r2, rd2, h12⟩ := a.2.2 i r1 rd1
  obtain ⟨r3, rd3, h23⟩ := b.2.2 i r2 rd2
  exact ⟨r3, rd3, fun f hf => (h23 f hf).trans (h12 f hf)⟩

theorem OnlyField1.mono {h1 h2 : Rows 12} {S T : Finset ℕ}
    (a : OnlyField1 h1 h2 S) (hsub : S ⊆ T) : OnlyField1 h1 h2 T :=
  ⟨a.1, fun i hi => a.2.1 i (fun h => hi (hsub h)), a.2.2⟩

theorem OnlyField1.update1 {h : Rows 12} {S : Finset ℕ} {c : ℕ} {row : Fin 12 → Word} {w : Word}
    (hc : c ∈ S) (rd : h.lookup c = some row) :
    OnlyField1 h (h.insert c (Function.update row 1 w)) S := by
  refine ⟨?_, fun i hi => Finmap.lookup_insert_of_ne _ (fun eq => hi (eq ▸ hc)), ?_⟩
  · ext i; by_cases hi : i = c
    · subst hi; simp [Finmap.mem_keys, Finmap.mem_of_lookup_eq_some rd]
    · simp [Finmap.mem_keys, hi]
  · intro i r1 rd1
    by_cases hi : i = c
    · subst hi
      rw [rd] at rd1; obtain rfl := Option.some.inj rd1
      exact ⟨Function.update row 1 w, Finmap.lookup_insert _, fun f hf => Function.update_of_ne hf ..⟩
    · exact ⟨r1, (Finmap.lookup_insert_of_ne _ hi).trans rd1, fun _ _ => rfl⟩

theorem OnlyField1.size_eq {h1 h2 : Rows 12} {S : Finset ℕ} (a : OnlyField1 h1 h2 S) :
    h2.keys.card = h1.keys.card := congrArg Finset.card a.1

theorem ListAt.front_eq {h desc pt w xs} (hl : ListAt h desc pt w xs) :
    w = Arena.front xs .nil := by
  cases xs with
  | nil => exact hl
  | cons c cs => exact hl.1

theorem ListAt.mono_field1 {h1 h2 desc pt w xs S} (hl : ListAt h1 desc pt w xs)
    (hmod : OnlyField1 h1 h2 S) (hdis : ∀ c ∈ xs, c ∉ S)
    (hdesc : ∀ c ∈ xs, desc c ∉ S) : ListAt h2 desc pt w xs := by
  induction xs generalizing w with
  | nil => exact hl
  | cons c cs ih =>
    obtain ⟨hw, ⟨⟨row, rd, r0, r1⟩, ⟨dRow, drd, d4, d5⟩⟩, tail⟩ := hl
    exact ⟨hw,
      ⟨⟨row, (hmod.2.1 c (hdis c (.head _))).trans rd, r0, r1⟩,
       ⟨dRow, (hmod.2.1 (desc c) (hdesc c (.head _))).trans drd, d4, d5⟩⟩,
      ih tail (fun x hx => hdis x (.tail _ hx)) (fun x hx => hdesc x (.tail _ hx))⟩

theorem ListAt.cell_update1 {h desc pt c next w} (hc : CellAt h desc pt c next)
    (hne : desc c ≠ c) :
    ∃ row, h.lookup c = some row ∧
      CellAt (h.insert c (Function.update row 1 w)) desc pt c w := by
  obtain ⟨⟨row, rd, r0, _⟩, ⟨dRow, drd, d4, d5⟩⟩ := hc
  refine ⟨row, rd,
    ⟨Function.update row 1 w, Finmap.lookup_insert _, by simpa using r0, Function.update_self ..⟩,
    ⟨dRow, (Finmap.lookup_insert_of_ne _ hne).trans drd, d4, d5⟩⟩

theorem ListAt.last_eq {h desc pt w xs c} (hl : ListAt h desc pt w xs)
    (hlast : xs.getLast? = some c) : CellAt h desc pt c .nil := by
  induction xs generalizing w with
  | nil => simp at hlast
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; exact hl.2.1
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some c := by simpa using hlast
      exact ih hl.2.2 hlast'

/-- Helper: sets `flag := .nil` iff `x ≠ nilR`, else `flag := .scalar 1`. -/
def setNeNil (x nilR flag : Fin 16) : SortCode :=
  .branch (.equal x nilR) (assign (.constant 1 flag)) (assign (.clear flag))

private theorem setNeNil_exec (s : SortMem) (x nilR flag : Fin 16) (hnil : s.reg nilR = .nil) :
    (setNeNil x nilR flag).exec s =
      some (s.put flag (if s.reg x = .nil then .scalar 1 else .nil)) := by
  by_cases h : s.reg x = .nil <;>
    simp [setNeNil, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, hnil, h]

/-- Compare cells in `reg 5` and `reg 6` by `ptLE` (`toLex`).
Sets `reg 14 := .nil` if `ptLE (pt c5) (pt c6)`, else `reg 14 := .scalar 1`.
Touches ONLY registers `9, 10, 11, 12, 14` and does NOT touch the heap. -/
def cmpCells : SortCode :=
  .seq (ops [.read 5 0 9, .read 6 0 10, .read 9 4 11, .read 10 4 12])
    (.branch (.less 11 12) (assign (.clear 14))
      (.branch (.less 12 11) (assign (.constant 1 14))
        (.seq (ops [.read 9 5 11, .read 10 5 12])
          (.branch (.less 12 11) (assign (.constant 1 14)) (assign (.clear 14))))))

private theorem cmpCells_exec (s : SortMem) {ca cb : ℕ} {desc : ℕ → ℕ}
    {pt : ℕ → Point} {na nb : Word}
    (ha : s.reg 5 = .ptr ca) (hb : s.reg 6 = .ptr cb)
    (hca : CellAt s.heap desc pt ca na) (hcb : CellAt s.heap desc pt cb nb) :
    ∃ t, cmpCells.exec s = some t ∧
      t.heap = s.heap ∧
      t.reg 14 = (if ptLE (pt ca) (pt cb) then .nil else .scalar 1) ∧
      (∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → t.reg r = s.reg r) := by
  obtain ⟨⟨ra, rda, ra0, _⟩, ⟨da, dda, da4, da5⟩⟩ := hca
  obtain ⟨⟨rb, rdb, rb0, _⟩, ⟨db, ddb, db4, db5⟩⟩ := hcb
  let s1 := (((s.put 9 (.ptr (desc ca))).put 10 (.ptr (desc cb))).put 11 (.scalar (pt ca).1)).put
    12 (.scalar (pt cb).1)
  have hev1 : (ops [.read 5 0 9, .read 6 0 10, .read 9 4 11, .read 10 4 12] : SortCode).exec s =
      some s1 := by
    simp [ops, Script.exec, Atom.exec, Store.put, ha, hb, rda, rdb, ra0, rb0, dda, ddb, da4, db4, s1]
  have hs1_11 : s1.reg 11 = .scalar (pt ca).1 := by simp [s1, Store.put]
  have hs1_12 : s1.reg 12 = .scalar (pt cb).1 := by simp [s1, Store.put]
  have hs1_9 : s1.reg 9 = .ptr (desc ca) := by simp [s1, Store.put]
  have hs1_10 : s1.reg 10 = .ptr (desc cb) := by simp [s1, Store.put]
  have hkeep1 : ∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → s1.reg r = s.reg r := by
    intro r h9 h10 h11 h12
    simp [s1, Store.put, Function.update_of_ne, h9, h10, h11, h12]
  by_cases hx1 : (pt ca).1 < (pt cb).1
  · have hle : ptLE (pt ca) (pt cb) := (ptLE_iff _ _).mpr (.inl hx1)
    refine ⟨s1.put 14 .nil, ?_, rfl, by simp [hle, Store.put], ?_⟩
    · simp [cmpCells, Script.exec, hev1, Comparison.target, hs1_11, hs1_12, hx1, assign, Atom.exec,
        Assignment.eval]
    · intro r h9 h10 h11 h12 h14
      simp [Store.put, Function.update_of_ne h14, hkeep1 r h9 h10 h11 h12]
  · by_cases hx2 : (pt cb).1 < (pt ca).1
    · have hnle : ¬ ptLE (pt ca) (pt cb) := by
        rw [ptLE_iff]; rintro (h | ⟨h1, _⟩) <;> linarith
      refine ⟨s1.put 14 (.scalar 1), ?_, rfl, by simp [hnle, Store.put], ?_⟩
      · simp [cmpCells, Script.exec, hev1, Comparison.target, hs1_11, hs1_12, hx1, hx2, assign,
          Atom.exec, Assignment.eval]
      · intro r h9 h10 h11 h12 h14
        simp [Store.put, Function.update_of_ne h14, hkeep1 r h9 h10 h11 h12]
    · have hxeq : (pt ca).1 = (pt cb).1 := le_antisymm (not_lt.mp hx2) (not_lt.mp hx1)
      let s2 := (s1.put 11 (.scalar (pt ca).2)).put 12 (.scalar (pt cb).2)
      have hs1h : s1.heap = s.heap := rfl
      have hev2 : (ops [.read 9 5 11, .read 10 5 12] : SortCode).exec s1 = some s2 := by
        simp [ops, Script.exec, Atom.exec, Store.put, hs1_9, hs1_10, hs1h, dda, ddb, da5, db5, s2]
      have hs2_11 : s2.reg 11 = .scalar (pt ca).2 := by simp [s2, Store.put]
      have hs2_12 : s2.reg 12 = .scalar (pt cb).2 := by simp [s2, Store.put]
      have hkeep2 : ∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → s2.reg r = s.reg r := by
        intro r h9 h10 h11 h12
        simp [s2, Store.put, Function.update_of_ne, h11, h12, hkeep1 r h9 h10 h11 h12]
      by_cases hy : (pt cb).2 < (pt ca).2
      · have hnle : ¬ ptLE (pt ca) (pt cb) := by
          rw [ptLE_iff]; rintro (h | ⟨_, h2⟩) <;> linarith
        refine ⟨s2.put 14 (.scalar 1), ?_, rfl, by simp [hnle, Store.put], ?_⟩
        · simp [cmpCells, Script.exec, hev1, hev2, Comparison.target, hs1_11, hs1_12, hs2_11,
            hs2_12, hx1, hx2, hy, assign, Atom.exec, Assignment.eval]
        · intro r h9 h10 h11 h12 h14
          simp [Store.put, Function.update_of_ne h14, hkeep2 r h9 h10 h11 h12]
      · have hle : ptLE (pt ca) (pt cb) := (ptLE_iff _ _).mpr (.inr ⟨hxeq, not_lt.mp hy⟩)
        refine ⟨s2.put 14 .nil, ?_, rfl, by simp [hle, Store.put], ?_⟩
        · simp [cmpCells, Script.exec, hev1, hev2, Comparison.target, hs1_11, hs1_12, hs2_11,
            hs2_12, hx1, hx2, hy, assign, Atom.exec, Assignment.eval]
        · intro r h9 h10 h11 h12 h14
          simp [Store.put, Function.update_of_ne h14, hkeep2 r h9 h10 h11 h12]

private theorem cmpCells_cost : cmpCells.cost ≤ 24 := by decide

/-! #### 4a. `countLen`: count length of list in `reg 0` into `reg 15` -/

def countInit : SortCode :=
  .seq (ops [.assignment (.clear 13), .assignment (.constant 0 15),
    .assignment (.constant 1 11), .assignment (.copy 0 9)])
    (setNeNil 9 13 14)

def countStep : SortCode :=
  .seq (ops [.assignment (.arithmetic .add 15 11 15), .read 9 1 9])
    (setNeNil 9 13 14)

def countLen : Routine 16 12 :=
  .seq 14 (countInit.code 14) (.repeatWhile (.equal 14 13) 14 (countStep.code 14))

private theorem countLoop_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs : List ℕ) (acc : ℕ)
    (hl : ListAt s.heap desc pt (s.reg 9) xs)
    (h13 : s.reg 13 = .nil) (h11 : s.reg 11 = .scalar 1) (h15 : s.reg 15 = .scalar (acc : ℝ))
    (h14 : s.reg 14 = (if s.reg 9 = .nil then .scalar 1 else .nil)) :
    ∃ t, (Routine.repeatWhile (.equal 14 13) 14 (countStep.code 14)).Runs s t
        (10 * xs.length + 1) s.size ∧
      t.heap = s.heap ∧
      t.reg 15 = .scalar ((acc + xs.length : ℕ) : ℝ) ∧
      t.reg 13 = .nil ∧
      t.reg 0 = s.reg 0 := by
  induction xs generalizing s acc with
  | nil =>
    have h9 : s.reg 9 = .nil := hl
    have hstop : (Comparison.equal 14 13).target s = some false := by
      simp [Comparison.target, h14, h9, h13]
    exact ⟨s, (Routine.while_done hstop).mono (by omega) le_rfl, rfl, by simpa using h15, h13, rfl⟩
  | cons c cs ih =>
    obtain ⟨h9, ⟨⟨row, rd, _, r1⟩, _⟩, tail⟩ := hl
    have hgo : (Comparison.equal 14 13).target s = some true := by
      simp [Comparison.target, h14, h9, h13]
    let s1 := (s.put 15 (.scalar ((acc + 1 : ℕ) : ℝ))).put 9 (Arena.front cs .nil)
    let s2 := s1.put 14 (if Arena.front cs .nil = .nil then .scalar 1 else .nil)
    have hev : countStep.exec s = some s2 := by
      have hev1 : (ops [.assignment (.arithmetic .add 15 11 15), .read 9 1 9] : SortCode).exec s =
          some s1 := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
          h15, h11, h9, rd, r1, s1]
      have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put, h13]
      have h9_1 : s1.reg 9 = Arena.front cs .nil := by simp [s1, Store.put]
      simp [countStep, Script.exec, hev1, setNeNil_exec s1 9 13 14 h13_1, h9_1, s2]
    have step1 := (countStep.sound 14 hev).1
    have hcost : countStep.cost ≤ 8 := by decide
    have h9_2 : s2.reg 9 = Arena.front cs .nil := by simp [s2, s1, Store.put]
    have h13_2 : s2.reg 13 = .nil := by simp [s2, s1, Store.put, h13]
    have h11_2 : s2.reg 11 = .scalar 1 := by simp [s2, s1, Store.put, h11]
    have h15_2 : s2.reg 15 = .scalar ((acc + 1 : ℕ) : ℝ) := by simp [s2, s1, Store.put]
    have h14_2 : s2.reg 14 = (if s2.reg 9 = .nil then .scalar 1 else .nil) := by
      rw [h9_2]; rfl
    obtain ⟨t, run2, hth, ht15, ht13, ht0⟩ := ih s2 (acc + 1) (h9_2.symm ▸ tail) h13_2 h11_2 h15_2 h14_2
    have htot := Routine.while_step hgo step1 run2
    refine ⟨t, htot.mono (by simp only [List.length_cons]; omega) (by simp [s2, s1, Store.size, Store.put]),
      hth, ?_, ht13, ht0.trans (by simp [s2, s1, Store.put])⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 cs.length] using ht15

theorem countLen_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs : List ℕ)
    (hl : ListAt s.heap desc pt (s.reg 0) xs) :
    ∃ t, countLen.Runs s t (10 * xs.length + 14) s.size ∧
      t.heap = s.heap ∧
      t.reg 15 = .scalar (xs.length : ℝ) ∧
      t.reg 13 = .nil ∧
      t.reg 0 = s.reg 0 := by
  let s1 := (((s.put 13 .nil).put 15 (.scalar 0)).put 11 (.scalar 1)).put 9 (s.reg 0)
  let s2 := s1.put 14 (if s.reg 0 = .nil then .scalar 1 else .nil)
  have hev : countInit.exec s = some s2 := by
    have hev1 : (ops [.assignment (.clear 13), .assignment (.constant 0 15),
        .assignment (.constant 1 11), .assignment (.copy 0 9)] : SortCode).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1]
    have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put]
    have h9_1 : s1.reg 9 = s.reg 0 := by simp [s1, Store.put]
    simp [countInit, Script.exec, hev1, setNeNil_exec s1 9 13 14 h13_1, h9_1, s2]
  have step1 := (countInit.sound 14 hev).1
  have hcost : countInit.cost ≤ 12 := by decide
  have h9_2 : s2.reg 9 = s.reg 0 := by simp [s2, s1, Store.put]
  have h13_2 : s2.reg 13 = .nil := by simp [s2, s1, Store.put]
  have h11_2 : s2.reg 11 = .scalar 1 := by simp [s2, s1, Store.put]
  have h15_2 : s2.reg 15 = .scalar ((0 : ℕ) : ℝ) := by simp [s2, s1, Store.put]
  have h14_2 : s2.reg 14 = (if s2.reg 9 = .nil then .scalar 1 else .nil) := by
    rw [h9_2]; rfl
  obtain ⟨t, run2, hth, ht15, ht13, ht0⟩ := countLoop_runs s2 xs 0 (h9_2.symm ▸ hl) h13_2 h11_2 h15_2 h14_2
  have htot := Routine.seq_runs 14 step1 run2
  refine ⟨t, htot.mono (by omega) (by simp [s2, s1, Store.size, Store.put]),
    hth, by simpa using ht15, ht13, ht0.trans (by simp [s2, s1, Store.put])⟩

/-! #### 4b. `splitRun`: split `reg 9` after `reg 1 = .scalar w` (`w ≥ 1`) into prefix & remainder `reg 10` -/

/-- Sets `reg 14 := .nil` iff `reg 10 < reg 1` AND `reg 11 ≠ .nil`, else `.scalar 1`. -/
def splitCheck : SortCode :=
  .seq (.atom (.read 9 1 11))
    (.branch (.less 10 1) (setNeNil 11 13 14) (assign (.constant 1 14)))

def splitInit : SortCode :=
  .seq (ops [.assignment (.constant 1 10), .assignment (.constant 1 12)]) splitCheck

def splitStep : SortCode :=
  .seq (ops [.assignment (.copy 11 9), .assignment (.arithmetic .add 10 12 10)]) splitCheck

def splitFinish : SortCode :=
  ops [.read 9 1 10, .write 9 1 13]

def splitNonEmpty : Routine 16 12 :=
  .seq 14 (splitInit.code 14)
    (.seq 14 (.repeatWhile (.equal 14 13) 14 (splitStep.code 14)) (splitFinish.code 14))

def splitRun : Routine 16 12 :=
  .branch (.equal 9 13) ((assign (.clear 10) : SortCode).code 14) splitNonEmpty

private theorem splitCheck_exec (s : SortMem) {c : ℕ} {desc : ℕ → ℕ} {pt : ℕ → Point} {next : Word}
    {cnt w : ℕ} (h9 : s.reg 9 = .ptr c) (hc : CellAt s.heap desc pt c next)
    (h10 : s.reg 10 = .scalar (cnt : ℝ)) (h1 : s.reg 1 = .scalar (w : ℝ)) (h13 : s.reg 13 = .nil) :
    let s' := (s.put 11 next).put 14 (if cnt < w ∧ next ≠ .nil then .nil else .scalar 1)
    splitCheck.exec s = some s' := by
  obtain ⟨⟨row, rd, _, r1⟩, _⟩ := hc
  let s1 := s.put 11 next
  have hev1 : (Atom.read 9 1 11 : Atom 16 12).exec s = some s1 := by
    simp [Atom.exec, h9, rd, r1, s1]
  have h10_1 : s1.reg 10 = .scalar (cnt : ℝ) := by simp [s1, Store.put, h10]
  have h1_1 : s1.reg 1 = .scalar (w : ℝ) := by simp [s1, Store.put, h1]
  have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put, h13]
  have h11_1 : s1.reg 11 = next := by simp [s1, Store.put]
  by_cases hlt : cnt < w
  · have hltR : (cnt : ℝ) < (w : ℝ) := Nat.cast_lt.mpr hlt
    have hbr : (Comparison.less 10 1).target s1 = some true := by
      simp [Comparison.target, h10_1, h1_1, hltR]
    simp only [splitCheck, Script.exec, hev1, Option.bind_some, hbr,
      setNeNil_exec s1 11 13 14 h13_1, h11_1]
    by_cases hne : next = .nil <;> simp [hlt, hne, s1]
  · have hltR : ¬ ((cnt : ℝ) < (w : ℝ)) := by exact_mod_cast hlt
    have hbr : (Comparison.less 10 1).target s1 = some false := by
      simp [Comparison.target, h10_1, h1_1, hltR]
    simp only [splitCheck, Script.exec, hev1, Option.bind_some, hbr, Bool.false_eq_true,
      ↓reduceIte, hlt, false_and]
    simp [assign, Script.exec, Atom.exec, Assignment.eval, s1]

private theorem splitLoop_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point}
    {c : ℕ} (cs : List ℕ) (cnt w : ℕ) (hcw : cnt ≤ w)
    (h9 : s.reg 9 = .ptr c) (hc : CellAt s.heap desc pt c (Arena.front cs .nil))
    (htail : ListAt s.heap desc pt (Arena.front cs .nil) cs)
    (h1 : s.reg 1 = .scalar (w : ℝ)) (h10 : s.reg 10 = .scalar (cnt : ℝ))
    (h12 : s.reg 12 = .scalar 1) (h13 : s.reg 13 = .nil)
    (h11 : s.reg 11 = Arena.front cs .nil)
    (h14 : s.reg 14 = (if cnt < w ∧ Arena.front cs .nil ≠ .nil then .nil else .scalar 1)) :
    let k := min (w - cnt) cs.length
    ∃ t last, (Routine.repeatWhile (.equal 14 13) 14 (splitStep.code 14)).Runs s t
        (16 * k + 1) s.size ∧
      t.heap = s.heap ∧
      ((c :: cs).take (k + 1)).getLast? = some last ∧
      t.reg 9 = .ptr last ∧
      CellAt s.heap desc pt last (Arena.front (cs.drop k) .nil) ∧
      ListAt s.heap desc pt (Arena.front (cs.drop k) .nil) (cs.drop k) ∧
      (∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 14 → t.reg r = s.reg r) := by
  induction cs generalizing s c cnt with
  | nil =>
    have hstop : (Comparison.equal 14 13).target s = some false := by
      simp [Comparison.target, h14, h13]
    simp only [List.length_nil, Nat.min_zero, List.drop_zero]
    refine ⟨s, c, (Routine.while_done hstop).mono (by simp) le_rfl, rfl,
      by simp, h9, hc, htail, fun _ _ _ _ _ => rfl⟩
  | cons c' cs' ih =>
    by_cases hlt : cnt < w
    · have hgo : (Comparison.equal 14 13).target s = some true := by
        simp [Comparison.target, h14, hlt, h13]
      obtain ⟨_, hc', tail'⟩ := htail
      let s1 := (s.put 9 (.ptr c')).put 10 (.scalar ((cnt + 1 : ℕ) : ℝ))
      let s2 := (s1.put 11 (Arena.front cs' .nil)).put 14
        (if cnt + 1 < w ∧ Arena.front cs' .nil ≠ .nil then .nil else .scalar 1)
      have hev1 : (ops [.assignment (.copy 11 9), .assignment (.arithmetic .add 10 12 10)] : SortCode).exec s =
          some s1 := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
          h11, h10, h12, s1]
      have h9_1 : s1.reg 9 = .ptr c' := by simp [s1, Store.put]
      have h10_1 : s1.reg 10 = .scalar ((cnt + 1 : ℕ) : ℝ) := by simp [s1, Store.put]
      have h1_1 : s1.reg 1 = .scalar (w : ℝ) := by simp [s1, Store.put, h1]
      have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put, h13]
      have hev2 := splitCheck_exec s1 h9_1 hc' h10_1 h1_1 h13_1
      have hev : splitStep.exec s = some s2 := by
        simp only [splitStep, Script.exec, hev1, Option.bind_some]; exact hev2
      have step1 := (splitStep.sound 14 hev).1
      have hcost : splitStep.cost ≤ 14 := by decide
      have h9_2 : s2.reg 9 = .ptr c' := by simp [s2, s1, Store.put]
      have h1_2 : s2.reg 1 = .scalar (w : ℝ) := by simp [s2, s1, Store.put, h1]
      have h10_2 : s2.reg 10 = .scalar ((cnt + 1 : ℕ) : ℝ) := by simp [s2, s1, Store.put]
      have h12_2 : s2.reg 12 = .scalar 1 := by simp [s2, s1, Store.put, h12]
      have h13_2 : s2.reg 13 = .nil := by simp [s2, s1, Store.put, h13]
      have h11_2 : s2.reg 11 = Arena.front cs' .nil := by simp [s2, Store.put]
      have h14_2 : s2.reg 14 = (if cnt + 1 < w ∧ Arena.front cs' .nil ≠ .nil then .nil else .scalar 1) := by
        simp [s2, Store.put]
      obtain ⟨t, last, run2, hth, hlast, ht9, htcell, httail, htkeep⟩ :=
        ih s2 (cnt + 1) (by omega) h9_2 hc' tail' h1_2 h10_2 h12_2 h13_2 h11_2 h14_2
      have hk : min (w - cnt) (c' :: cs').length = min (w - (cnt + 1)) cs'.length + 1 := by
        simp only [List.length_cons]; omega
      have htake : ((c :: c' :: cs').take (min (w - cnt) (c' :: cs').length + 1)).getLast? =
          ((c' :: cs').take (min (w - (cnt + 1)) cs'.length + 1)).getLast? := by
        rw [hk]
        simp only [List.take_succ_cons]
        have hne_take : (c' :: cs').take (min (w - (cnt + 1)) cs'.length + 1) ≠ [] := by simp
        exact List.getLast?_cons_of_ne_nil hne_take
      have hdrop : (c' :: cs').drop (min (w - cnt) (c' :: cs').length) =
          cs'.drop (min (w - (cnt + 1)) cs'.length) := by
        rw [hk, List.drop_succ_cons]
      have htot := Routine.while_step hgo step1 run2
      refine ⟨t, last, htot.mono (by rw [hk]; omega)
          (by simp [s2, s1, Store.size, Store.put]),
        hth, htake.trans hlast, ht9, hdrop ▸ htcell, hdrop ▸ httail, ?_⟩
      intro r hr9 hr10 hr11 hr14
      exact (htkeep r hr9 hr10 hr11 hr14).trans (by
        simp [s2, s1, Store.put, Function.update_of_ne, hr9, hr10, hr11, hr14])
    · have hk : min (w - cnt) (c' :: cs').length = 0 := by omega
      have hstop : (Comparison.equal 14 13).target s = some false := by
        simp [Comparison.target, h14, hlt, h13]
      dsimp only
      rw [hk]
      refine ⟨s, c, (Routine.while_done hstop).mono (by omega) le_rfl, rfl,
        by simp, h9, hc, htail, fun _ _ _ _ _ => rfl⟩

theorem splitRun_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs : List ℕ) (w : ℕ)
    (hw : 1 ≤ w) (hnd : xs.Nodup)
    (hdesc : ∀ c ∈ xs, desc c ∉ xs)
    (hl : ListAt s.heap desc pt (s.reg 9) xs)
    (h1 : s.reg 1 = .scalar (w : ℝ)) (h13 : s.reg 13 = .nil) :
    ∃ t, splitRun.Runs s t (16 * min w xs.length + 24) s.size ∧
      OnlyField1 s.heap t.heap xs.toFinset ∧
      ListAt t.heap desc pt (s.reg 9) (xs.take w) ∧
      ListAt t.heap desc pt (t.reg 10) (xs.drop w) ∧
      (∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → t.reg r = s.reg r) := by
  cases xs with
  | nil =>
    have h9 : s.reg 9 = .nil := hl
    have hbr : (Comparison.equal 9 13).target s = some true := by simp [Comparison.target, h9, h13]
    let t := s.put 10 .nil
    have step := ((assign (.clear 10) : SortCode).sound 14 (s := s) (t := t) rfl).1
    have htot := Routine.branch_runs (Q := splitNonEmpty) hbr step
    refine ⟨t, htot.mono (by change 1 + 1 ≤ _; omega) (max_self _).le,
      OnlyField1.refl _ _, by simp only [List.take_nil]; exact h9, by simp [t, Store.put]; rfl,
      fun r _ h10 _ _ _ => by simp [t, Store.put, Function.update_of_ne h10]⟩
  | cons c cs =>
    obtain ⟨h9, hc, htail⟩ := hl
    have hbr : (Comparison.equal 9 13).target s = some false := by simp [Comparison.target, h9, h13]
    let s1 := (s.put 10 (.scalar 1)).put 12 (.scalar 1)
    let s2 := (s1.put 11 (Arena.front cs .nil)).put 14
      (if 1 < w ∧ Arena.front cs .nil ≠ .nil then .nil else .scalar 1)
    have hev1 : (ops [.assignment (.constant 1 10), .assignment (.constant 1 12)] : SortCode).exec s =
        some s1 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1]
    have h9_1 : s1.reg 9 = .ptr c := by simp [s1, Store.put, h9]
    have h10_1 : s1.reg 10 = .scalar ((1 : ℕ) : ℝ) := by simp [s1, Store.put]
    have h1_1 : s1.reg 1 = .scalar (w : ℝ) := by simp [s1, Store.put, h1]
    have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put, h13]
    have hev_init : splitInit.exec s = some s2 := by
      simp only [splitInit, Script.exec, hev1, Option.bind_some]
      exact splitCheck_exec s1 h9_1 hc h10_1 h1_1 h13_1
    have step1 := (splitInit.sound 14 hev_init).1
    have hcost1 : splitInit.cost ≤ 14 := by decide
    have h9_2 : s2.reg 9 = .ptr c := by simp [s2, s1, Store.put, h9]
    have h1_2 : s2.reg 1 = .scalar (w : ℝ) := by simp [s2, s1, Store.put, h1]
    have h10_2 : s2.reg 10 = .scalar ((1 : ℕ) : ℝ) := by simp [s2, s1, Store.put]
    have h12_2 : s2.reg 12 = .scalar 1 := by simp [s2, s1, Store.put]
    have h13_2 : s2.reg 13 = .nil := by simp [s2, s1, Store.put, h13]
    have h11_2 : s2.reg 11 = Arena.front cs .nil := by simp [s2, Store.put]
    have h14_2 : s2.reg 14 = (if 1 < w ∧ Arena.front cs .nil ≠ .nil then .nil else .scalar 1) := by
      simp [s2, Store.put]
    obtain ⟨m, last, run2, hmh, hlast, hm9, hmcell, hmtail, hmkeep⟩ :=
      splitLoop_runs s2 cs 1 w hw h9_2 hc htail h1_2 h10_2 h12_2 h13_2 h11_2 h14_2
    let k := min (w - 1) cs.length
    have hwk : k + 1 = min w (c :: cs).length := by simp only [List.length_cons, k]; omega
    have htake_eq : (c :: cs).take w = (c :: cs).take (k + 1) := by
      by_cases hle : w ≤ (c :: cs).length
      · have : k + 1 = w := by rw [hwk]; exact Nat.min_eq_left hle
        rw [this]
      · have h1' : (c :: cs).length ≤ w := by omega
        have h2' : (c :: cs).length ≤ k + 1 := by rw [hwk]; exact (Nat.min_eq_right h1').ge
        rw [List.take_of_length_le h1', List.take_of_length_le h2']
    have hdrop_eq : (c :: cs).drop w = cs.drop k := by
      have hw' : w = (w - 1) + 1 := by omega
      rw [hw', List.drop_succ_cons]
      by_cases hle : w - 1 ≤ cs.length
      · have : k = w - 1 := Nat.min_eq_left hle
        rw [this]
      · have h1' : cs.length ≤ w - 1 := by omega
        have h2' : cs.length ≤ k := by dsimp [k]; omega
        rw [List.drop_of_length_le h1', List.drop_of_length_le h2']
    have hlast_in_take : last ∈ (c :: cs).take (k + 1) := List.mem_of_getLast? hlast
    have hlast_mem : last ∈ c :: cs := List.mem_of_mem_take hlast_in_take
    have hlast_not_drop : last ∉ cs.drop k := by
      have hnd_app : ((c :: cs).take (k + 1) ++ (c :: cs).drop (k + 1)).Nodup := by
        simpa [List.take_append_drop] using hnd
      have hdis := (List.nodup_append.mp hnd_app).2.2 last hlast_in_take
      rw [List.drop_succ_cons] at hdis
      intro hmem; exact hdis last hmem rfl
    obtain ⟨⟨lRow, lRd, l0, l1⟩, ⟨ldRow, ldRd, ld4, ld5⟩⟩ := hmcell
    have h13_m : m.reg 13 = .nil := (hmkeep 13 (by decide) (by decide) (by decide) (by decide)).trans h13_2
    let t : SortMem := ⟨Function.update m.reg 10 (Arena.front (cs.drop k) .nil),
      m.heap.insert last (Function.update lRow 1 .nil)⟩
    have hev3 : splitFinish.exec m = some t := by
      let m1 := m.put 10 (Arena.front (cs.drop k) .nil)
      have hm1 : (Atom.read 9 1 10 : Atom 16 12).exec m = some m1 := by
        simp [Atom.exec, hm9, hmh, lRd, l1, m1]; rfl
      have hm2 : (Atom.write 9 1 13 : Atom 16 12).exec m1 = some t := by
        simp [Atom.exec, hm9, h13_m, hmh, lRd, t, m1, Store.put]
      simp [splitFinish, ops, Script.exec, hm1, hm2]
    have step3 := (splitFinish.sound 14 hev3).1
    have hcost3 : splitFinish.cost ≤ 4 := by decide
    have hne_whole := Routine.seq_runs 14 step1 (Routine.seq_runs 14 run2 step3)
    have htot := Routine.branch_runs (P := (assign (.clear 10) : SortCode).code 14) hbr hne_whole
    have hmod : OnlyField1 s.heap t.heap (c :: cs).toFinset := by
      change OnlyField1 s.heap (m.heap.insert last (Function.update lRow 1 .nil)) (c :: cs).toFinset
      rw [hmh]
      exact OnlyField1.update1 (List.mem_toFinset.mpr hlast_mem) lRd
    have hmod_last : OnlyField1 s.heap t.heap {last} := by
      change OnlyField1 s.heap (m.heap.insert last (Function.update lRow 1 .nil)) {last}
      rw [hmh]
      exact OnlyField1.update1 (Finset.mem_singleton_self last) lRd
    -- Build `ListAt t.heap desc pt (.ptr c) ((c :: cs).take (k + 1))`
    have htake_at : ListAt t.heap desc pt (s.reg 9) ((c :: cs).take (k + 1)) := by
      have hprefix : ∀ (ys : List ℕ) (w0 : Word),
          ys.Nodup → ys ≠ [] →
          ys.getLast? = some last →
          (∀ x ∈ ys, x ∈ c :: cs) →
          ListAt s.heap desc pt w0 ys →
          -- Wait: every element of `ys` except `last` has same next pointer in `s.heap`!
          -- Actually, in `c :: cs`, every element `x` of `take (k + 1)` before `last` has the same next pointer in `s.heap`!
          True := fun _ _ _ _ _ _ _ => trivial
      -- Direct induction on `k` over `c :: cs`:
      have haux : ∀ (l : List ℕ) (n : ℕ) (w0 : Word),
          l.Nodup → (∀ x ∈ l, x ∈ c :: cs) →
          ListAt s.heap desc pt w0 l →
          (l.take (n + 1)).getLast? = some last →
          (∀ x ∈ l.take (n + 1), x ≠ last → t.heap.lookup x = s.heap.lookup x) →
          ListAt t.heap desc pt w0 (l.take (n + 1)) := by
        intro l
        induction l with
        | nil => intro n w0 _ _ _ h; simp at h
        | cons a as ih' =>
          intro n w0 hndl hsubl hll hlastl hkeep
          obtain ⟨haNotAs, hndas⟩ := List.nodup_cons.mp hndl
          obtain ⟨hw0, ⟨⟨arow, ard, a0, a1⟩, ⟨adRow, adrd, ad4, ad5⟩⟩, tail_l⟩ := hll
          have hdescA : desc a ≠ last := fun eq => hdesc a (hsubl a (.head _)) (eq ▸ hlast_mem)
          have htdescA : t.heap.lookup (desc a) = some adRow :=
            (hmod_last.2.1 (desc a) (by simp [hdescA])).trans adrd
          cases n with
          | zero =>
            simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, List.getLast?_singleton,
              Option.some.injEq] at hlastl ⊢
            subst hlastl
            have heq_row : arow = lRow := Option.some.inj (ard.symm.trans lRd)
            subst heq_row
            exact ⟨hw0, ⟨⟨Function.update arow 1 .nil, Finmap.lookup_insert _, by simpa using a0,
              Function.update_self ..⟩, ⟨adRow, htdescA, ad4, ad5⟩⟩, rfl⟩
          | succ n' =>
            cases as with
            | nil =>
              simp only [List.take_succ_cons, List.take_nil, List.getLast?_singleton,
                Option.some.injEq] at hlastl ⊢
              subst hlastl
              have heq_row : arow = lRow := Option.some.inj (ard.symm.trans lRd)
              subst heq_row
              exact ⟨hw0, ⟨⟨Function.update arow 1 .nil, Finmap.lookup_insert _, by simpa using a0,
                Function.update_self ..⟩, ⟨adRow, htdescA, ad4, ad5⟩⟩, rfl⟩
            | cons b bs =>
              simp only [List.take_succ_cons] at hlastl ⊢
              have hlast_tail : ((b :: bs).take (n' + 1)).getLast? = some last := by
                simpa [List.take_succ_cons] using hlastl
              have ha_ne_last : a ≠ last := fun eq =>
                haNotAs (eq ▸ List.mem_of_mem_take (List.mem_of_getLast? hlast_tail))
              have hta : t.heap.lookup a = some arow :=
                (hkeep a (.head _) ha_ne_last).trans ard
              have hfront_eq : Arena.front ((b :: bs).take (n' + 1)) .nil =
                  Arena.front (b :: bs) .nil := by simp [List.take_succ_cons]
              refine ⟨hw0, ⟨⟨arow, hta, a0, hfront_eq.symm ▸ a1⟩, ⟨adRow, htdescA, ad4, ad5⟩⟩, ?_⟩
              have hsub_ih := ih' n' (Arena.front (b :: bs) .nil) hndas
                (fun x hx => hsubl x (.tail _ hx)) tail_l hlast_tail
                (fun x hx hne => hkeep x (.tail _ hx) hne)
              simpa [List.take_succ_cons] using hsub_ih
      exact haux (c :: cs) k (s.reg 9) hnd (fun _ h => h) ⟨h9, hc, htail⟩ hlast
        (fun x _ hne => hmod_last.2.1 x (by simp [hne]))
    have hdrop_at : ListAt t.heap desc pt (t.reg 10) (cs.drop k) := by
      have ht10 : t.reg 10 = Arena.front (cs.drop k) .nil :=
        Function.update_self 10 (Arena.front (cs.drop k) .nil) m.reg
      rw [ht10]
      exact hmtail.mono_field1 hmod_last
        (fun x hx => by simp; intro eq; exact hlast_not_drop (eq ▸ hx))
        (fun x hx => by
          simp; intro eq
          exact hdesc x (.tail c (List.mem_of_mem_drop hx)) (eq ▸ hlast_mem))
    refine ⟨t, htot.mono (by rw [← hwk]; omega)
        (by simp [s2, s1, Store.size, Store.put, hmh]),
      hmod, htake_eq.symm ▸ htake_at, hdrop_eq.symm ▸ hdrop_at, ?_⟩
    intro r hr9 hr10 hr11 hr12 hr14
    change Function.update m.reg 10 _ r = s.reg r
    rw [Function.update_of_ne hr10, hmkeep r hr9 hr10 hr11 hr14]
    simp [s2, s1, Store.put, Function.update_of_ne, hr10, hr11, hr12, hr14]

/-! #### 4c. `walkTail`: advance `reg 8 = mTail` to end of list starting at `reg 9 = cur` -/

def walkInit : SortCode := setNeNil 9 13 14
def walkStep : SortCode :=
  .seq (ops [.assignment (.copy 9 8), .read 9 1 9]) (setNeNil 9 13 14)

def walkTail : Routine 16 12 :=
  .seq 14 (walkInit.code 14) (.repeatWhile (.equal 14 13) 14 (walkStep.code 14))

private theorem walkLoop_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point}
    {mLast : ℕ} (xs : List ℕ)
    (h8 : s.reg 8 = .ptr mLast) (hm : CellAt s.heap desc pt mLast (Arena.front xs .nil))
    (hl : ListAt s.heap desc pt (s.reg 9) xs)
    (h13 : s.reg 13 = .nil)
    (h14 : s.reg 14 = (if s.reg 9 = .nil then .scalar 1 else .nil)) :
    ∃ t last, (Routine.repeatWhile (.equal 14 13) 14 (walkStep.code 14)).Runs s t
        (10 * xs.length + 1) s.size ∧
      t.heap = s.heap ∧
      (mLast :: xs).getLast? = some last ∧
      t.reg 8 = .ptr last ∧
      (∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 14 → t.reg r = s.reg r) := by
  induction xs generalizing s mLast with
  | nil =>
    have h9 : s.reg 9 = .nil := hl
    have hstop : (Comparison.equal 14 13).target s = some false := by
      simp [Comparison.target, h14, h9, h13]
    exact ⟨s, mLast, (Routine.while_done hstop).mono (by omega) le_rfl, rfl, rfl, h8, fun _ _ _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨h9, hc, tail⟩ := hl
    have ⟨⟨row, rd, _, r1⟩, _⟩ := hc
    have hgo : (Comparison.equal 14 13).target s = some true := by
      simp [Comparison.target, h14, h9, h13]
    let s1 := (s.put 8 (.ptr c)).put 9 (Arena.front cs .nil)
    let s2 := s1.put 14 (if Arena.front cs .nil = .nil then .scalar 1 else .nil)
    have hev : walkStep.exec s = some s2 := by
      have hev1 : (ops [.assignment (.copy 9 8), .read 9 1 9] : SortCode).exec s = some s1 := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h9, rd, r1, s1]
      have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put, h13]
      have h9_1 : s1.reg 9 = Arena.front cs .nil := by simp [s1, Store.put]
      simp [walkStep, Script.exec, hev1, setNeNil_exec s1 9 13 14 h13_1, h9_1, s2]
    have step1 := (walkStep.sound 14 hev).1
    have hcost : walkStep.cost ≤ 8 := by decide
    have h8_2 : s2.reg 8 = .ptr c := by simp [s2, s1, Store.put]
    have h9_2 : s2.reg 9 = Arena.front cs .nil := by simp [s2, s1, Store.put]
    have h13_2 : s2.reg 13 = .nil := by simp [s2, s1, Store.put, h13]
    have h14_2 : s2.reg 14 = (if s2.reg 9 = .nil then .scalar 1 else .nil) := by
      rw [h9_2]; rfl
    obtain ⟨t, last, run2, hth, hlast, ht8, htkeep⟩ :=
      ih s2 h8_2 hc (h9_2.symm ▸ tail) h13_2 h14_2
    have htot := Routine.while_step hgo step1 run2
    refine ⟨t, last, htot.mono (by simp only [List.length_cons]; omega)
        (by simp [s2, s1, Store.size, Store.put]),
      hth, by rw [List.getLast?_cons_of_ne_nil (by simp)]; exact hlast, ht8, ?_⟩
    intro r hr8 hr9 hr14
    exact (htkeep r hr8 hr9 hr14).trans (by simp [s2, s1, Store.put, Function.update_of_ne, hr8, hr9, hr14])

theorem walkTail_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point}
    {mLast : ℕ} (xs : List ℕ)
    (h8 : s.reg 8 = .ptr mLast) (hm : CellAt s.heap desc pt mLast (Arena.front xs .nil))
    (hl : ListAt s.heap desc pt (s.reg 9) xs) (h13 : s.reg 13 = .nil) :
    ∃ t last, walkTail.Runs s t (10 * xs.length + 6) s.size ∧
      t.heap = s.heap ∧
      (mLast :: xs).getLast? = some last ∧
      t.reg 8 = .ptr last ∧
      (∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 14 → t.reg r = s.reg r) := by
  let s1 := s.put 14 (if s.reg 9 = .nil then .scalar 1 else .nil)
  have hev : walkInit.exec s = some s1 := setNeNil_exec s 9 13 14 h13
  have step1 := (walkInit.sound 14 hev).1
  have hcost : walkInit.cost ≤ 4 := by decide
  obtain ⟨t, last, run2, hth, hlast, ht8, htkeep⟩ :=
    walkLoop_runs s1 xs (by simp [s1, Store.put, h8]) hm (by simp [s1, Store.put, hl])
      (by simp [s1, Store.put, h13]) (by simp [s1, Store.put])
  have htot := Routine.seq_runs 14 step1 run2
  refine ⟨t, last, htot.mono (by omega) (by simp [s1, Store.size, Store.put]),
    hth, hlast, ht8, ?_⟩
  intro r hr8 hr9 hr14
  exact (htkeep r hr8 hr9 hr14).trans (by simp [s1, Store.put, Function.update_of_ne hr14])

/-! #### 4d. `mergeTwo`: merge non-empty sorted `reg 5` and sorted `reg 6` in-place into `(reg 7, reg 8)` -/

/-- Sets `reg 14 := .nil` iff BOTH `reg 5 ≠ .nil` AND `reg 6 ≠ .nil`. -/
def bothNeNil : SortCode :=
  .branch (.equal 5 13) (assign (.constant 1 14)) (setNeNil 6 13 14)

private theorem bothNeNil_exec (s : SortMem) (h13 : s.reg 13 = .nil) :
    bothNeNil.exec s =
      some (s.put 14 (if s.reg 5 ≠ .nil ∧ s.reg 6 ≠ .nil then .nil else .scalar 1)) := by
  by_cases h5 : s.reg 5 = .nil
  · simp [bothNeNil, Script.exec, Comparison.target, h5, h13, assign, Atom.exec, Assignment.eval]
  · have hbr : (Comparison.equal 5 13).target s = some false := by
      simp [Comparison.target, h5, h13]
    simp only [bothNeNil, Script.exec, hbr, setNeNil_exec s 6 13 14 h13]
    by_cases h6 : s.reg 6 = .nil <;> simp [h5, h6]

def mergePickHead : SortCode :=
  .seq cmpCells
    (.seq (.branch (.equal 14 13)
        (ops [.assignment (.copy 5 7), .assignment (.copy 5 8), .read 5 1 5])
        (ops [.assignment (.copy 6 7), .assignment (.copy 6 8), .read 6 1 6]))
      bothNeNil)

def mergeStep : SortCode :=
  .seq cmpCells
    (.seq (.branch (.equal 14 13)
        (ops [.write 8 1 5, .assignment (.copy 5 8), .read 5 1 5])
        (ops [.write 8 1 6, .assignment (.copy 6 8), .read 6 1 6]))
      bothNeNil)

def mergeTailAttach : SortCode :=
  .seq (.branch (.equal 5 13) (assign (.copy 6 9)) (assign (.copy 5 9)))
    (.atom (.write 8 1 9))

def mergeOnlyLeft : Routine 16 12 :=
  .seq 14 ((ops [.assignment (.copy 5 7), .assignment (.copy 5 8), .read 5 1 9] : SortCode).code 14)
    walkTail

def mergeBoth : Routine 16 12 :=
  .seq 14 (mergePickHead.code 14)
    (.seq 14 (.repeatWhile (.equal 14 13) 14 (mergeStep.code 14))
      (.seq 14 (mergeTailAttach.code 14) walkTail))

def mergeTwo : Routine 16 12 :=
  .branch (.equal 6 13) mergeOnlyLeft mergeBoth

/-- Functional list merge for specifying `mergeTwo`. -/
def listMerge (pt : ℕ → Point) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if ptLE (pt x) (pt y) then x :: listMerge pt xs (y :: ys)
    else y :: listMerge pt (x :: xs) ys

theorem listMerge_perm (pt : ℕ → Point) (xs ys : List ℕ) :
    (listMerge pt xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [listMerge]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [listMerge]
    | cons y ys ihy =>
      simp only [listMerge]
      split
      · exact (ihx (y :: ys)).cons x
      · exact (ihy.cons y).trans (List.perm_middle.symm)

theorem listMerge_pairwise (pt : ℕ → Point) {xs ys : List ℕ}
    (hx : (xs.map pt).Pairwise ptLE) (hy : (ys.map pt).Pairwise ptLE) :
    ((listMerge pt xs ys).map pt).Pairwise ptLE := by
  induction xs generalizing ys with
  | nil => simpa [listMerge] using hy
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [listMerge] using hx
    | cons y ys ihy =>
      simp only [listMerge]
      have hx' := List.pairwise_cons.mp (List.map_cons ▸ hx)
      have hy' := List.pairwise_cons.mp (List.map_cons ▸ hy)
      split
      · rename_i hle
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun q hq => ?_, ihx hx'.2 hy⟩
        have hmem : q ∈ ((xs ++ y :: ys).map pt) :=
          ((listMerge_perm pt xs (y :: ys)).map pt).mem_iff.mp hq
        rw [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hmem
        rcases hmem with h1 | rfl | h2
        · exact hx'.1 q h1
        · exact hle
        · exact ptLE_trans hle (hy'.1 q h2)
      · rename_i hnle
        have hle : ptLE (pt y) (pt x) := (ptLE_total (pt x) (pt y)).resolve_left hnle
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun q hq => ?_, ihy hy'.2⟩
        have hmem : q ∈ ((x :: xs ++ ys).map pt) :=
          ((listMerge_perm pt (x :: xs) ys).map pt).mem_iff.mp hq
        rw [List.cons_append, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hmem
        rcases hmem with rfl | h1 | h2
        · exact hle
        · exact ptLE_trans hle (hx'.1 q h1)
        · exact hy'.1 q h2

/-- A non-empty chain of cells where every cell except the last already links to the next
element of the chain, and the last cell is live (its field 1 will be linked by the caller). -/
def ChainPrefix (h : Rows 12) (desc : ℕ → ℕ) (pt : ℕ → Point) : List ℕ → Prop
  | [] => False
  | [c] => ∃ nxt, CellAt h desc pt c nxt
  | c :: c' :: cs => CellAt h desc pt c (.ptr c') ∧ ChainPrefix h desc pt (c' :: cs)

private theorem ChainPrefix.close {h desc pt pref rem mEnd}
    (hc : ChainPrefix h desc pt pref) (hlast : pref.getLast? = some mEnd)
    (hm : CellAt h desc pt mEnd (Arena.front rem .nil))
    (hrem : ListAt h desc pt (Arena.front rem .nil) rem) :
    ListAt h desc pt (Arena.front pref .nil) (pref ++ rem) := by
  induction pref with
  | nil => exact hc.elim
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨rfl, hm, hrem⟩
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some mEnd := by simpa using hlast
      exact ⟨rfl, hc.1, ih hc.2 hlast'⟩

private theorem mergeLoop_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point}
    {mLast : ℕ} (xs ys : List ℕ)
    (hnd : (mLast :: (xs ++ ys)).Nodup)
    (hdesc : ∀ c ∈ mLast :: (xs ++ ys), desc c ∉ mLast :: (xs ++ ys))
    (h8 : s.reg 8 = .ptr mLast)
    (hm : ∃ nextM, CellAt s.heap desc pt mLast nextM)
    (hx : ListAt s.heap desc pt (s.reg 5) xs)
    (hy : ListAt s.heap desc pt (s.reg 6) ys)
    (h13 : s.reg 13 = .nil)
    (h14 : s.reg 14 = (if s.reg 5 ≠ .nil ∧ s.reg 6 ≠ .nil then .nil else .scalar 1)) :
    ∃ t pref mEnd xs' ys',
      (Routine.repeatWhile (.equal 14 13) 14 (mergeStep.code 14)).Runs s t
        (40 * (xs.length + ys.length - (xs'.length + ys'.length)) + 1) s.size ∧
      OnlyField1 s.heap t.heap (mLast :: (xs ++ ys)).toFinset ∧
      pref.head? = some mLast ∧
      pref.getLast? = some mEnd ∧
      pref ++ (xs' ++ ys') = mLast :: listMerge pt xs ys ∧
      (xs' = [] ∨ ys' = []) ∧
      (pref ++ (xs' ++ ys')).Nodup ∧
      (∀ c ∈ pref ++ (xs' ++ ys'), c ∈ mLast :: (xs ++ ys)) ∧
      ChainPrefix t.heap desc pt pref ∧
      t.reg 8 = .ptr mEnd ∧
      ListAt t.heap desc pt (t.reg 5) xs' ∧
      ListAt t.heap desc pt (t.reg 6) ys' ∧
      (∀ r : Fin 16, r ≠ 5 → r ≠ 6 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 →
        t.reg r = s.reg r) := by
  suffices hgen : ∀ (n : ℕ) (s : SortMem) (mLast : ℕ) (xs ys : List ℕ),
      xs.length + ys.length = n →
      (mLast :: (xs ++ ys)).Nodup →
      (∀ c ∈ mLast :: (xs ++ ys), desc c ∉ mLast :: (xs ++ ys)) →
      s.reg 8 = .ptr mLast →
      (∃ nextM, CellAt s.heap desc pt mLast nextM) →
      ListAt s.heap desc pt (s.reg 5) xs →
      ListAt s.heap desc pt (s.reg 6) ys →
      s.reg 13 = .nil →
      s.reg 14 = (if s.reg 5 ≠ .nil ∧ s.reg 6 ≠ .nil then .nil else .scalar 1) →
      ∃ t pref mEnd xs' ys',
        (Routine.repeatWhile (.equal 14 13) 14 (mergeStep.code 14)).Runs s t
          (40 * (xs.length + ys.length - (xs'.length + ys'.length)) + 1) s.size ∧
        OnlyField1 s.heap t.heap (mLast :: (xs ++ ys)).toFinset ∧
        pref.head? = some mLast ∧
        pref.getLast? = some mEnd ∧
        pref ++ (xs' ++ ys') = mLast :: listMerge pt xs ys ∧
        (xs' = [] ∨ ys' = []) ∧
        (pref ++ (xs' ++ ys')).Nodup ∧
        (∀ c ∈ pref ++ (xs' ++ ys'), c ∈ mLast :: (xs ++ ys)) ∧
        ChainPrefix t.heap desc pt pref ∧
        t.reg 8 = .ptr mEnd ∧
        ListAt t.heap desc pt (t.reg 5) xs' ∧
        ListAt t.heap desc pt (t.reg 6) ys' ∧
        (∀ r : Fin 16, r ≠ 5 → r ≠ 6 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 →
          t.reg r = s.reg r) by
    exact hgen (xs.length + ys.length) s mLast xs ys rfl hnd hdesc h8 hm hx hy h13 h14
  intro n
  induction n with
  | zero =>
    intro s mLast xs ys hlen hnd _ h8 hm hx hy h13 h14
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hys : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs hys
    have h5 : s.reg 5 = .nil := hx
    have hstop : (Comparison.equal 14 13).target s = some false := by
      simp [Comparison.target, h14, h5, h13]
    exact ⟨s, [mLast], mLast, [], [], (Routine.while_done hstop).mono (by simp) le_rfl,
      OnlyField1.refl _ _, rfl, rfl, by simp [listMerge], .inl rfl, hnd, fun _ h => h, hm, h8, hx, hy,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    intro s mLast xs ys hlen hnd hdesc h8 hm hx hy h13 h14
    cases xs with
    | nil =>
      have h5 : s.reg 5 = .nil := hx
      have hstop : (Comparison.equal 14 13).target s = some false := by
        simp [Comparison.target, h14, h5, h13]
      exact ⟨s, [mLast], mLast, [], ys, (Routine.while_done hstop).mono (by simp) le_rfl,
        OnlyField1.refl _ _, rfl, rfl, by simp [listMerge], .inl rfl, hnd, fun _ h => h, hm, h8, hx, hy,
        fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | cons x xs' =>
      cases ys with
      | nil =>
        have h6 : s.reg 6 = .nil := hy
        have hstop : (Comparison.equal 14 13).target s = some false := by
          simp [Comparison.target, h14, h6, h13]
        exact ⟨s, [mLast], mLast, x :: xs', [], (Routine.while_done hstop).mono (by simp) le_rfl,
          OnlyField1.refl _ _, rfl, rfl, by simp [listMerge], .inr rfl, hnd, fun _ h => h, hm, h8, hx, hy,
          fun _ _ _ _ _ _ _ _ _ => rfl⟩
      | cons y ys' =>
        obtain ⟨h5, hxCell, hxTail⟩ := hx
        obtain ⟨h6, hyCell, hyTail⟩ := hy
        have hgo : (Comparison.equal 14 13).target s = some true := by
          simp [Comparison.target, h14, h5, h6, h13]
        obtain ⟨sCmp, hevCmp, hCmpH, hCmp14, hCmpKeep⟩ := cmpCells_exec s h5 h6 hxCell hyCell
        obtain ⟨nextM, hmCell⟩ := hm
        have h5_c : sCmp.reg 5 = .ptr x := (hCmpKeep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5
        have h6_c : sCmp.reg 6 = .ptr y := (hCmpKeep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6
        have h8_c : sCmp.reg 8 = .ptr mLast := (hCmpKeep 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
        have h13_c : sCmp.reg 13 = .nil := (hCmpKeep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13
        have hcostS : mergeStep.cost ≤ 36 := by decide
        have hmNotRest : mLast ∉ (x :: xs') ++ (y :: ys') := (List.nodup_cons.mp hnd).1
        have hndRest : ((x :: xs') ++ (y :: ys')).Nodup := (List.nodup_cons.mp hnd).2
        by_cases hle : ptLE (pt x) (pt y)
        · obtain ⟨mRow, mRd, hmCell'⟩ := ListAt.cell_update1 hmCell (w := .ptr x)
            (fun eq => hdesc mLast (.head _) (eq.symm ▸ .head _))
          obtain ⟨⟨xRow, xRd, x0, x1⟩, ⟨xdRow, xdRd, xd4, xd5⟩⟩ := hxCell
          have hxNeM : x ≠ mLast := fun eq => hmNotRest (eq ▸ .head _)
          let sMid : SortMem := ⟨Function.update (Function.update sCmp.reg 8 (.ptr x)) 5 (Arena.front xs' .nil),
            s.heap.insert mLast (Function.update mRow 1 (.ptr x))⟩
          let sNext := sMid.put 14 (if Arena.front xs' .nil ≠ .nil ∧ Word.ptr y ≠ .nil then .nil else .scalar 1)
          have hevStep : mergeStep.exec s = some sNext := by
            have hbr : (Comparison.equal 14 13).target sCmp = some true := by
              simp [Comparison.target, hCmp14, hle, h13_c]
            have hevOps : (ops [.write 8 1 5, .assignment (.copy 5 8), .read 5 1 5] : SortCode).exec sCmp =
                some sMid := by
              simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h8_c, h5_c, hCmpH,
                mRd, Finmap.lookup_insert_of_ne _ hxNeM, xRd, x1, sMid]
            have h13_m : sMid.reg 13 = .nil := by simp [sMid, h13_c]
            have h5_m : sMid.reg 5 = Arena.front xs' .nil := by simp [sMid]
            have h6_m : sMid.reg 6 = .ptr y := by simp [sMid, h6_c]
            simp only [mergeStep, Script.exec, hevCmp, Option.bind_some, hbr, ↓reduceIte,
              hevOps, bothNeNil_exec sMid h13_m, h5_m, h6_m, sNext]
          have step1 := (mergeStep.sound 14 hevStep).1
          have hmod1 : OnlyField1 s.heap sNext.heap {mLast} :=
            OnlyField1.update1 (Finset.mem_singleton_self mLast) mRd
          have hsub' : ∀ c ∈ x :: (xs' ++ (y :: ys')), c ∈ mLast :: ((x :: xs') ++ (y :: ys')) :=
            fun c hc => .tail _ hc
          have hdesc' : ∀ c ∈ x :: (xs' ++ (y :: ys')), desc c ∉ x :: (xs' ++ (y :: ys')) :=
            fun c hc hbad => hdesc c (hsub' c hc) (hsub' _ hbad)
          have hxCell1 : CellAt sNext.heap desc pt x (Arena.front xs' .nil) :=
            ⟨⟨xRow, (hmod1.2.1 x (by simp [hxNeM])).trans xRd, x0, x1⟩,
             ⟨xdRow, (hmod1.2.1 (desc x) (by simp; intro eq; exact hdesc x (.tail _ (.head _)) (eq ▸ .head _))).trans xdRd, xd4, xd5⟩⟩
          have hxTail1 : ListAt sNext.heap desc pt (sNext.reg 5) xs' := by
            have h5n : sNext.reg 5 = Arena.front xs' .nil := by simp [sNext, sMid, Store.put]
            rw [h5n]
            exact hxTail.mono_field1 hmod1
              (fun c hc => by simp; intro eq; exact hmNotRest (eq ▸ .tail x (List.mem_append_left _ hc)))
              (fun c hc => by simp; intro eq; exact hdesc c (.tail _ (.tail x (List.mem_append_left _ hc))) (eq ▸ .head _))
          have hy1 : ListAt sNext.heap desc pt (sNext.reg 6) (y :: ys') := by
            have h6n : sNext.reg 6 = .ptr y := by simp [sNext, sMid, Store.put, h6_c]
            rw [h6n]
            have hyS : ListAt s.heap desc pt (.ptr y) (y :: ys') := ⟨rfl, hyCell, hyTail⟩
            exact hyS.mono_field1 hmod1
              (fun c hc => by simp; intro eq; exact hmNotRest (eq ▸ List.mem_append_right _ hc))
              (fun c hc => by simp; intro eq; exact hdesc c (.tail _ (List.mem_append_right _ hc)) (eq ▸ .head _))
          obtain ⟨t, pref, mEnd, xs2, ys2, run2, hmod2, hhd2, hlast2, heq2, hempty2, hnd2, hsub2, hch2, ht8, htx, hty, htkeep⟩ :=
            ih sNext x xs' (y :: ys') (by simp only [List.length_cons] at hlen ⊢; omega)
              hndRest hdesc' (by simp [sNext, sMid, Store.put]) ⟨_, hxCell1⟩ hxTail1 hy1
              (by simp [sNext, sMid, Store.put, h13_c])
              (by simp [sNext, sMid, Store.put, h6_c])
          have htot := Routine.while_step hgo step1 run2
          have hmod : OnlyField1 s.heap t.heap (mLast :: ((x :: xs') ++ (y :: ys'))).toFinset :=
            (hmod1.mono (by simp)).trans (hmod2.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact .tail _ hc))
          have hlen_sub : xs2.length + ys2.length ≤ xs'.length + (y :: ys').length := by
            have := congrArg List.length heq2
            have hpl : 1 ≤ pref.length := by cases pref with | nil => simp at hhd2 | cons _ _ => simp
            have hml : (listMerge pt xs' (y :: ys')).length = xs'.length + (y :: ys').length := by
              rw [(listMerge_perm pt xs' (y :: ys')).length_eq, List.length_append]
            rw [List.length_append, List.length_append, List.length_cons, hml] at this; omega
          have hmCellT : CellAt t.heap desc pt mLast (.ptr x) := by
            have hmNot2 : mLast ∉ (x :: (xs' ++ (y :: ys'))).toFinset := by
              simp only [List.mem_toFinset]; exact hmNotRest
            have hdescMNot2 : desc mLast ∉ (x :: (xs' ++ (y :: ys'))).toFinset := by
              simp only [List.mem_toFinset]; intro h; exact hdesc mLast (.head _) (.tail _ h)
            obtain ⟨⟨r1, rd1, f0, f1⟩, ⟨d1, drd1, d4, d5⟩⟩ := hmCell'
            exact ⟨⟨r1, (hmod2.2.1 mLast hmNot2).trans rd1, f0, f1⟩,
              ⟨d1, (hmod2.2.1 (desc mLast) hdescMNot2).trans drd1, d4, d5⟩⟩
          have hch : ChainPrefix t.heap desc pt (mLast :: pref) := by
            cases pref with
            | nil => simp at hhd2
            | cons p ps =>
              simp only [List.head?_cons, Option.some.injEq] at hhd2
              subst hhd2; exact ⟨hmCellT, hch2⟩
          refine ⟨t, mLast :: pref, mEnd, xs2, ys2,
            htot.mono (by simp only [List.length_cons] at hlen_sub ⊢; omega)
              (by simp [Store.size, hmod1.size_eq]),
            hmod, rfl, by rw [List.getLast?_cons_of_ne_nil (by cases pref <;> simp at hhd2 ⊢)]; exact hlast2,
            by rw [List.cons_append, heq2]; simp [listMerge, hle],
            hempty2, List.nodup_cons.mpr ⟨fun h => hmNotRest (by simpa using hsub2 _ h), hnd2⟩,
            fun c hc => by rcases List.mem_cons.mp hc with rfl | ht; exact .head _; exact .tail _ (hsub2 c ht),
            hch, ht8, htx, hty, ?_⟩
          intro r hr5 hr6 hr8 hr9 hr10 hr11 hr12 hr14
          exact (htkeep r hr5 hr6 hr8 hr9 hr10 hr11 hr12 hr14).trans (by
            simp only [sNext, sMid, Store.put, Function.update_of_ne hr14, Function.update_of_ne hr5,
              Function.update_of_ne hr8]
            exact hCmpKeep r hr9 hr10 hr11 hr12 hr14)
        · -- Choose `y`!
          obtain ⟨mRow, mRd, hmCell'⟩ := ListAt.cell_update1 hmCell (w := .ptr y)
            (fun eq => hdesc mLast (.head _) (eq.symm ▸ .head _))
          obtain ⟨⟨yRow, yRd, y0, y1⟩, ⟨ydRow, ydRd, yd4, yd5⟩⟩ := hyCell
          have hyNeM : y ≠ mLast := fun eq => hmNotRest (eq ▸ List.mem_append_right _ (.head _))
          let sMid : SortMem := ⟨Function.update (Function.update sCmp.reg 8 (.ptr y)) 6 (Arena.front ys' .nil),
            s.heap.insert mLast (Function.update mRow 1 (.ptr y))⟩
          let sNext := sMid.put 14 (if Word.ptr x ≠ .nil ∧ Arena.front ys' .nil ≠ .nil then .nil else .scalar 1)
          have hevStep : mergeStep.exec s = some sNext := by
            have hbr : (Comparison.equal 14 13).target sCmp = some false := by
              simp [Comparison.target, hCmp14, hle, h13_c]
            have hevOps : (ops [.write 8 1 6, .assignment (.copy 6 8), .read 6 1 6] : SortCode).exec sCmp =
                some sMid := by
              simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h8_c, h6_c, hCmpH,
                mRd, Finmap.lookup_insert_of_ne _ hyNeM, yRd, y1, sMid]
            have h13_m : sMid.reg 13 = .nil := by simp [sMid, h13_c]
            have h5_m : sMid.reg 5 = .ptr x := by simp [sMid, h5_c]
            have h6_m : sMid.reg 6 = Arena.front ys' .nil := by simp [sMid]
            simp only [mergeStep, Script.exec, hevCmp, Option.bind_some, hbr,
              Bool.false_eq_true, ↓reduceIte, hevOps, bothNeNil_exec sMid h13_m, h5_m, h6_m, sNext]
          have step1 := (mergeStep.sound 14 hevStep).1
          have hmod1 : OnlyField1 s.heap sNext.heap {mLast} :=
            OnlyField1.update1 (Finset.mem_singleton_self mLast) mRd
          have hperm_rest : (y :: ((x :: xs') ++ ys')).Perm ((x :: xs') ++ (y :: ys')) :=
            List.perm_middle.symm
          have hnd' : (y :: ((x :: xs') ++ ys')).Nodup := hperm_rest.nodup_iff.mpr hndRest
          have hsub' : ∀ c ∈ y :: ((x :: xs') ++ ys'), c ∈ mLast :: ((x :: xs') ++ (y :: ys')) :=
            fun c hc => .tail _ (hperm_rest.mem_iff.mp hc)
          have hdesc' : ∀ c ∈ y :: ((x :: xs') ++ ys'), desc c ∉ y :: ((x :: xs') ++ ys') :=
            fun c hc hbad => hdesc c (hsub' c hc) (hsub' _ hbad)
          have hyCell1 : CellAt sNext.heap desc pt y (Arena.front ys' .nil) :=
            ⟨⟨yRow, (hmod1.2.1 y (by simp [hyNeM])).trans yRd, y0, y1⟩,
             ⟨ydRow, (hmod1.2.1 (desc y) (by simp; intro eq; exact hdesc y (.tail _ (List.mem_append_right _ (.head _))) (eq ▸ .head _))).trans ydRd, yd4, yd5⟩⟩
          have hx1 : ListAt sNext.heap desc pt (sNext.reg 5) (x :: xs') := by
            have h5n : sNext.reg 5 = .ptr x := by simp [sNext, sMid, Store.put, h5_c]
            rw [h5n]
            have hxS : ListAt s.heap desc pt (.ptr x) (x :: xs') := ⟨rfl, hxCell, hxTail⟩
            exact hxS.mono_field1 hmod1
              (fun c hc => by simp; intro eq; exact hmNotRest (eq ▸ List.mem_append_left _ hc))
              (fun c hc => by simp; intro eq; exact hdesc c (.tail _ (List.mem_append_left _ hc)) (eq ▸ .head _))
          have hyTail1 : ListAt sNext.heap desc pt (sNext.reg 6) ys' := by
            have h6n : sNext.reg 6 = Arena.front ys' .nil := by simp [sNext, sMid, Store.put]
            rw [h6n]
            exact hyTail.mono_field1 hmod1
              (fun c hc => by simp; intro eq; exact hmNotRest (eq ▸ List.mem_append_right _ (.tail _ hc)))
              (fun c hc => by simp; intro eq; exact hdesc c (.tail _ (List.mem_append_right _ (.tail _ hc))) (eq ▸ .head _))
          obtain ⟨t, pref, mEnd, xs2, ys2, run2, hmod2, hhd2, hlast2, heq2, hempty2, hnd2, hsub2, hch2, ht8, htx, hty, htkeep⟩ :=
            ih sNext y (x :: xs') ys' (by simp only [List.length_cons] at hlen ⊢; omega)
              hnd' hdesc' (by simp [sNext, sMid, Store.put]) ⟨_, hyCell1⟩ hx1 hyTail1
              (by simp [sNext, sMid, Store.put, h13_c])
              (by simp [sNext, sMid, Store.put, h5_c])
          have htot := Routine.while_step hgo step1 run2
          have hmod : OnlyField1 s.heap t.heap (mLast :: ((x :: xs') ++ (y :: ys'))).toFinset :=
            (hmod1.mono (by simp)).trans (hmod2.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact hsub' c hc))
          have hlen_sub : xs2.length + ys2.length ≤ (x :: xs').length + ys'.length := by
            have := congrArg List.length heq2
            have hpl : 1 ≤ pref.length := by cases pref with | nil => simp at hhd2 | cons _ _ => simp
            have hml : (listMerge pt (x :: xs') ys').length = (x :: xs').length + ys'.length := by
              rw [(listMerge_perm pt (x :: xs') ys').length_eq, List.length_append]
            rw [List.length_append, List.length_append, List.length_cons, hml] at this; omega
          have hmCellT : CellAt t.heap desc pt mLast (.ptr y) := by
            have hmNot2 : mLast ∉ (y :: ((x :: xs') ++ ys')).toFinset := by
              simp only [List.mem_toFinset]; intro h; exact hmNotRest (hperm_rest.mem_iff.mp h)
            have hdescMNot2 : desc mLast ∉ (y :: ((x :: xs') ++ ys')).toFinset := by
              simp only [List.mem_toFinset]; intro h; exact hdesc mLast (.head _) (hsub' _ h)
            obtain ⟨⟨r1, rd1, f0, f1⟩, ⟨d1, drd1, d4, d5⟩⟩ := hmCell'
            exact ⟨⟨r1, (hmod2.2.1 mLast hmNot2).trans rd1, f0, f1⟩,
              ⟨d1, (hmod2.2.1 (desc mLast) hdescMNot2).trans drd1, d4, d5⟩⟩
          have hch : ChainPrefix t.heap desc pt (mLast :: pref) := by
            cases pref with
            | nil => simp at hhd2
            | cons p ps =>
              simp only [List.head?_cons, Option.some.injEq] at hhd2
              subst hhd2; exact ⟨hmCellT, hch2⟩
          refine ⟨t, mLast :: pref, mEnd, xs2, ys2,
            htot.mono (by simp only [List.length_cons] at hlen_sub ⊢; omega)
              (by simp [Store.size, hmod1.size_eq]),
            hmod, rfl, by rw [List.getLast?_cons_of_ne_nil (by cases pref <;> simp at hhd2 ⊢)]; exact hlast2,
            by rw [List.cons_append, heq2]; simp [listMerge, hle],
            hempty2, List.nodup_cons.mpr ⟨fun h => hmNotRest (hperm_rest.mem_iff.mp (hsub2 _ h)), hnd2⟩,
            fun c hc => by rcases List.mem_cons.mp hc with rfl | ht; exact .head _; exact hsub' c (hsub2 c ht),
            hch, ht8, htx, hty, ?_⟩
          intro r hr5 hr6 hr8 hr9 hr10 hr11 hr12 hr14
          exact (htkeep r hr5 hr6 hr8 hr9 hr10 hr11 hr12 hr14).trans (by
            simp only [sNext, sMid, Store.put, Function.update_of_ne hr14, Function.update_of_ne hr6,
              Function.update_of_ne hr8]
            exact hCmpKeep r hr9 hr10 hr11 hr12 hr14)

theorem mergeTwo_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs ys : List ℕ)
    (hne : xs ≠ []) (hnd : (xs ++ ys).Nodup)
    (hdesc : ∀ c ∈ xs ++ ys, desc c ∉ xs ++ ys)
    (hx : ListAt s.heap desc pt (s.reg 5) xs)
    (hy : ListAt s.heap desc pt (s.reg 6) ys)
    (h13 : s.reg 13 = .nil) :
    let zs := listMerge pt xs ys
    ∃ t last, mergeTwo.Runs s t (40 * (xs.length + ys.length) + 60) s.size ∧
      OnlyField1 s.heap t.heap (xs ++ ys).toFinset ∧
      ListAt t.heap desc pt (t.reg 7) zs ∧
      zs.getLast? = some last ∧
      t.reg 8 = .ptr last ∧
      (∀ r : Fin 16, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 →
        t.reg r = s.reg r) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs' =>
    cases ys with
    | nil =>
      obtain ⟨h5, hxCell, hxTail⟩ := hx
      have h6 : s.reg 6 = .nil := hy
      have hbr : (Comparison.equal 6 13).target s = some true := by simp [Comparison.target, h6, h13]
      have ⟨⟨xRow, xRd, _, x1⟩, _⟩ := hxCell
      let s1 := ((s.put 7 (.ptr x)).put 8 (.ptr x)).put 9 (Arena.front xs' .nil)
      have hev1 : (ops [.assignment (.copy 5 7), .assignment (.copy 5 8), .read 5 1 9] : SortCode).exec s =
          some s1 := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h5, xRd, x1, s1]
      have step1 := ((ops [.assignment (.copy 5 7), .assignment (.copy 5 8), .read 5 1 9] : SortCode).sound 14 hev1).1
      have hcost1 : (ops [.assignment (.copy 5 7), .assignment (.copy 5 8), .read 5 1 9] : SortCode).cost ≤ 6 := by decide
      obtain ⟨t, last, hwalk, hth, hlast, ht8, htkeep⟩ :=
        walkTail_runs s1 xs' (by simp [s1, Store.put]) hxCell (by rw [show s1.reg 9 = Arena.front xs' .nil by simp [s1, Store.put]]; exact hxTail) (by simp [s1, Store.put, h13])
      have htot := Routine.branch_runs (Q := mergeBoth) hbr (Routine.seq_runs 14 step1 hwalk)
      refine ⟨t, last, htot.mono (by simp only [List.length_cons, List.length_nil]; omega)
          (by simp [s1, Store.size, Store.put]),
        hth ▸ OnlyField1.refl _ _, ?_, by simpa [listMerge] using hlast, ht8, ?_⟩
      · have ht7 : t.reg 7 = .ptr x := (htkeep 7 (by decide) (by decide) (by decide)).trans (by simp [s1, Store.put])
        rw [hth, ht7]; simp only [listMerge]; exact ⟨rfl, hxCell, hxTail⟩
      · intro r _ _ hr7 hr8 hr9 _ _ _ hr14
        exact (htkeep r hr8 hr9 hr14).trans (by simp [s1, Store.put, Function.update_of_ne, hr7, hr8, hr9])
    | cons y ys' =>
      obtain ⟨h5, hxCell, hxTail⟩ := hx
      obtain ⟨h6, hyCell, hyTail⟩ := hy
      have hbr6 : (Comparison.equal 6 13).target s = some false := by simp [Comparison.target, h6, h13]
      obtain ⟨sCmp, hevCmp, hCmpH, hCmp14, hCmpKeep⟩ := cmpCells_exec s h5 h6 hxCell hyCell
      have h5_c : sCmp.reg 5 = .ptr x := (hCmpKeep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5
      have h6_c : sCmp.reg 6 = .ptr y := (hCmpKeep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6
      have h13_c : sCmp.reg 13 = .nil := (hCmpKeep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13
      have hcostPick : mergePickHead.cost ≤ 36 := by decide
      have hcostAttach : mergeTailAttach.cost ≤ 6 := by decide
      -- Helper to finish after `mergePickHead` sets up `(mHead, xs1, ys1)`!
      have finishAfterPick :
          ∀ (s1 : SortMem) (mHead : ℕ) (xs1 ys1 : List ℕ),
            s1.heap = s.heap →
            mHead :: listMerge pt xs1 ys1 = listMerge pt (x :: xs') (y :: ys') →
            (mHead :: (xs1 ++ ys1)).Perm ((x :: xs') ++ (y :: ys')) →
            xs1.length + ys1.length + 1 = (x :: xs').length + (y :: ys').length →
            s1.reg 7 = .ptr mHead →
            s1.reg 8 = .ptr mHead →
            (∃ nxt, CellAt s.heap desc pt mHead nxt) →
            ListAt s.heap desc pt (s1.reg 5) xs1 →
            ListAt s.heap desc pt (s1.reg 6) ys1 →
            s1.reg 13 = .nil →
            s1.reg 14 = (if s1.reg 5 ≠ .nil ∧ s1.reg 6 ≠ .nil then .nil else .scalar 1) →
            (mergePickHead.code 14).Runs s s1 36 s.size →
            (∀ r : Fin 16, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 →
              s1.reg r = s.reg r) →
            ∃ t last, mergeTwo.Runs s t (40 * ((x :: xs').length + (y :: ys').length) + 60) s.size ∧
              OnlyField1 s.heap t.heap ((x :: xs') ++ (y :: ys')).toFinset ∧
              ListAt t.heap desc pt (t.reg 7) (listMerge pt (x :: xs') (y :: ys')) ∧
              (listMerge pt (x :: xs') (y :: ys')).getLast? = some last ∧
              t.reg 8 = .ptr last ∧
              (∀ r : Fin 16, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 →
                t.reg r = s.reg r) := by
        intro s1 mHead xs1 ys1 hs1h heqM hperm1 hlen1 hs1_7 hs1_8 hmH hxs1 hys1 hs1_13 hs1_14 stepPick hs1keep
        have hnd1 : (mHead :: (xs1 ++ ys1)).Nodup := hperm1.nodup_iff.mpr hnd
        have hdesc1 : ∀ c ∈ mHead :: (xs1 ++ ys1), desc c ∉ mHead :: (xs1 ++ ys1) :=
          fun c hc hb => hdesc c (hperm1.mem_iff.mp hc) (hperm1.mem_iff.mp hb)
        obtain ⟨m, pref, mEnd, xs2, ys2, runLoop, hmodLoop, hhdP, hlastP, heqP, hempty2, hndP, hsubP, hchP, hm8, hmx, hmy, hmkeep⟩ :=
          mergeLoop_runs s1 xs1 ys1 hnd1 hdesc1 hs1_8 (hs1h.symm ▸ hmH) (hs1h.symm ▸ hxs1) (hs1h.symm ▸ hys1) hs1_13 hs1_14
        have hm13 : m.reg 13 = .nil := (hmkeep 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_13
        have hm7 : m.reg 7 = .ptr mHead := (hmkeep 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_7
        -- Extract `CellAt m.heap desc pt mEnd` from `hchP`!
        have hmEndCell : ∃ nxt, CellAt m.heap desc pt mEnd nxt := by
          clear * - hchP hlastP
          induction pref with
          | nil => exact hchP.elim
          | cons a as ih =>
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlastP
              subst hlastP; exact hchP
            | cons b bs =>
              exact ih (by simpa using hlastP) hchP.2
        obtain ⟨_, hmEndC⟩ := hmEndCell
        have hmEndMem : mEnd ∈ pref := List.mem_of_getLast? hlastP
        have hmEndNotRem : mEnd ∉ xs2 ++ ys2 := by
          have hdis := (List.nodup_append.mp hndP).2.2 mEnd hmEndMem
          intro h; exact hdis mEnd h rfl
        have hdescMEnd : desc mEnd ≠ mEnd := fun eq =>
          hdesc1 mEnd (hsubP mEnd (List.mem_append_left _ hmEndMem)) (eq.symm ▸ hsubP mEnd (List.mem_append_left _ hmEndMem))
        obtain ⟨eRow, eRd, hmEndC'⟩ := ListAt.cell_update1 hmEndC (w := Arena.front (xs2 ++ ys2) .nil) hdescMEnd
        have hremList : ListAt m.heap desc pt (if m.reg 5 = .nil then m.reg 6 else m.reg 5) (xs2 ++ ys2) := by
          rcases hempty2 with rfl | rfl
          · have h5nil : m.reg 5 = .nil := hmx
            simp only [h5nil, ↓reduceIte, List.nil_append]; exact hmy
          · cases xs2 with
            | nil =>
              have h5nil : m.reg 5 = .nil := hmx
              simp only [h5nil, ↓reduceIte, List.nil_append]; exact hmy
            | cons a as =>
              have h5ptr : m.reg 5 = .ptr a := hmx.1
              simp only [h5ptr, reduceCtorEq, ↓reduceIte, List.append_nil]; exact h5ptr ▸ hmx
        have hremW : (if m.reg 5 = .nil then m.reg 6 else m.reg 5) = Arena.front (xs2 ++ ys2) .nil :=
          hremList.front_eq
        let m2 : SortMem := ⟨Function.update m.reg 9 (Arena.front (xs2 ++ ys2) .nil),
          m.heap.insert mEnd (Function.update eRow 1 (Arena.front (xs2 ++ ys2) .nil))⟩
        have hevAtt : mergeTailAttach.exec m = some m2 := by
          by_cases h5 : m.reg 5 = .nil
          · have hbr : (Comparison.equal 5 13).target m = some true := by simp [Comparison.target, h5, hm13]
            have h6eq : m.reg 6 = Arena.front (xs2 ++ ys2) .nil := by simpa [h5] using hremW
            simp [mergeTailAttach, Script.exec, hbr, assign, Atom.exec, Assignment.eval, Store.put,
              h6eq, hm8, eRd, m2]
          · have hbr : (Comparison.equal 5 13).target m = some false := by simp [Comparison.target, h5, hm13]
            have h5eq : m.reg 5 = Arena.front (xs2 ++ ys2) .nil := by simpa [h5] using hremW
            simp [mergeTailAttach, Script.exec, hbr, assign, Atom.exec, Assignment.eval, Store.put,
              h5eq, hm8, eRd, m2]
        have stepAtt := (mergeTailAttach.sound 14 hevAtt).1
        have hmodAtt : OnlyField1 m.heap m2.heap {mEnd} :=
          OnlyField1.update1 (Finset.mem_singleton_self mEnd) eRd
        have hremList2 : ListAt m2.heap desc pt (m2.reg 9) (xs2 ++ ys2) := by
          have h9 : m2.reg 9 = Arena.front (xs2 ++ ys2) .nil :=
            Function.update_self 9 (Arena.front (xs2 ++ ys2) .nil) m.reg
          rw [h9]
          exact (hremW ▸ hremList).mono_field1 hmodAtt
            (fun c hc => by simp; intro eq; exact hmEndNotRem (eq ▸ hc))
            (fun c hc => by
              simp; intro eq
              exact hdesc1 c (hsubP c (List.mem_append_right _ hc)) (eq ▸ hsubP mEnd (List.mem_append_left _ hmEndMem)))
        have hchP2 : ChainPrefix m2.heap desc pt pref := by
          -- Every cell in `pref` except `mEnd` is untouched by `hmodAtt`, and `mEnd` has `hmEndC'`!
          have haux : ∀ (l : List ℕ), l.Nodup → (∀ c ∈ l, c ∈ pref) →
              ChainPrefix m.heap desc pt l → l.getLast? = some mEnd →
              ChainPrefix m2.heap desc pt l := by
            intro l
            induction l with
            | nil => intro _ _ h _; exact h
            | cons a as ih' =>
              intro hndl hsubl hcl hlastl
              cases as with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlastl
                subst hlastl; exact ⟨_, hmEndC'⟩
              | cons b bs =>
                obtain ⟨haNot, hndas⟩ := List.nodup_cons.mp hndl
                have hlast' : (b :: bs).getLast? = some mEnd := by simpa using hlastl
                have haNeEnd : a ≠ mEnd := fun eq => haNot (eq ▸ List.mem_of_getLast? hlast')
                have hdaNeEnd : desc a ≠ mEnd := fun eq =>
                  hdesc1 a (hsubP a (List.mem_append_left _ (hsubl a (.head _))))
                    (eq ▸ hsubP mEnd (List.mem_append_left _ hmEndMem))
                obtain ⟨⟨ar, ard, a0, a1⟩, ⟨ad, adrd, ad4, ad5⟩⟩ := hcl.1
                exact ⟨⟨⟨ar, (hmodAtt.2.1 a (by simp [haNeEnd])).trans ard, a0, a1⟩,
                        ⟨ad, (hmodAtt.2.1 (desc a) (by simp [hdaNeEnd])).trans adrd, ad4, ad5⟩⟩,
                  ih' hndas (fun c hc => hsubl c (.tail _ hc)) hcl.2 hlast'⟩
          exact haux pref (List.nodup_append.mp hndP).1 (fun _ h => h) hchP hlastP
        have hfull2 : ListAt m2.heap desc pt (.ptr mHead) (pref ++ (xs2 ++ ys2)) := by
          have hfrontP : Arena.front pref .nil = .ptr mHead := by
            cases pref with
            | nil => simp at hhdP
            | cons p _ => simp only [List.head?_cons, Option.some.injEq] at hhdP; subst hhdP; rfl
          rw [← hfrontP]
          exact hchP2.close hlastP hmEndC' (by simpa [m2] using hremList2)
        obtain ⟨t, last, runWalk, hth, hlastW, ht8, htkeep⟩ :=
          walkTail_runs m2 (xs2 ++ ys2) (by simp [m2, hm8]) hmEndC' hremList2 (by simp [m2, hm13])
        have hlastFull : (pref ++ (xs2 ++ ys2)).getLast? = some last := by
          cases hrem : xs2 ++ ys2 with
          | nil =>
            rw [hrem] at hlastW
            simp only [List.getLast?_singleton, Option.some.injEq] at hlastW
            subst hlastW; simpa using hlastP
          | cons r rs =>
            rw [hrem] at hlastW
            rw [List.getLast?_append_of_ne_nil _ (by simp)]
            have hneR : r :: rs ≠ [] := by simp
            rw [List.getLast?_cons_of_ne_nil hneR] at hlastW
            exact hlastW
        have hmodFinal : OnlyField1 s.heap t.heap ((x :: xs') ++ (y :: ys')).toFinset := by
          rw [hth]
          have h1 : OnlyField1 s.heap m.heap ((x :: xs') ++ (y :: ys')).toFinset := by
            rw [← hs1h]
            exact hmodLoop.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact hperm1.mem_iff.mp hc)
          have h2 : OnlyField1 m.heap m2.heap ((x :: xs') ++ (y :: ys')).toFinset :=
            hmodAtt.mono (by intro c hc; rw [Finset.mem_singleton] at hc; subst c
                             exact List.mem_toFinset.mpr (hperm1.mem_iff.mp (hsubP mEnd (List.mem_append_left _ hmEndMem))))
          exact h1.trans h2
        have hsz1 : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs1h
        have hszm : m.size = s.size := (hmodLoop.size_eq).trans hsz1
        have hszm2 : m2.size = s.size := (hmodAtt.size_eq).trans hszm
        have hlen_le : xs2.length + ys2.length ≤ xs1.length + ys1.length := by
          have := congrArg List.length heqP
          have hpl : 1 ≤ pref.length := by cases pref with | nil => simp at hhdP | cons _ _ => simp
          have hml : (listMerge pt xs1 ys1).length = xs1.length + ys1.length := by
            rw [(listMerge_perm pt xs1 ys1).length_eq, List.length_append]
          simp only [List.length_append, List.length_cons, hml] at this; omega
        have hwhole := Routine.branch_runs (P := mergeOnlyLeft) hbr6
          (Routine.seq_runs 14 stepPick (Routine.seq_runs 14 runLoop (Routine.seq_runs 14 stepAtt runWalk)))
        refine ⟨t, last, hwhole.mono (by simp only [List.length_append] at *; omega) (by omega),
          hmodFinal, ?_, ?_, ht8, ?_⟩
        · have ht7 : t.reg 7 = .ptr mHead :=
            (htkeep 7 (by decide) (by decide) (by decide)).trans (by simp [m2, hm7])
          rw [hth, ht7, ← heqM, ← heqP]; exact hfull2
        · rw [← heqM, ← heqP]; exact hlastFull
        · intro r hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr14
          exact (htkeep r hr8 hr9 hr14).trans (by
            simp only [m2, Function.update_of_ne hr9]
            exact (hmkeep r hr5 hr6 hr8 hr9 hr10 hr11 hr12 hr14).trans
              (hs1keep r hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr14))
      -- Now split on `ptLE (pt x) (pt y)` for `mergePickHead`!
      by_cases hle : ptLE (pt x) (pt y)
      · have ⟨⟨xRow, xRd, _, x1⟩, _⟩ := hxCell
        let sMid := ((sCmp.put 7 (.ptr x)).put 8 (.ptr x)).put 5 (Arena.front xs' .nil)
        let s1 := sMid.put 14 (if Arena.front xs' .nil ≠ .nil ∧ Word.ptr y ≠ .nil then .nil else .scalar 1)
        have hevPick : mergePickHead.exec s = some s1 := by
          have hbr : (Comparison.equal 14 13).target sCmp = some true := by
            simp [Comparison.target, hCmp14, hle, h13_c]
          have hevOps : (ops [.assignment (.copy 5 7), .assignment (.copy 5 8), .read 5 1 5] : SortCode).exec sCmp =
              some sMid := by
            simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h5_c, hCmpH, xRd, x1, sMid]
          have h13_m : sMid.reg 13 = .nil := by simp [sMid, Store.put, h13_c]
          have h5_m : sMid.reg 5 = Arena.front xs' .nil := by simp [sMid, Store.put]
          have h6_m : sMid.reg 6 = .ptr y := by simp [sMid, Store.put, h6_c]
          simp only [mergePickHead, Script.exec, hevCmp, Option.bind_some, hbr,
            ↓reduceIte, hevOps, bothNeNil_exec sMid h13_m, h5_m, h6_m, s1]
        have stepPick := ((mergePickHead.sound 14 hevPick).1).mono hcostPick le_rfl
        exact finishAfterPick s1 x xs' (y :: ys') hCmpH
          (by simp [listMerge, hle]) List.Perm.rfl (by simp; omega)
          (by simp [s1, sMid, Store.put]) (by simp [s1, sMid, Store.put])
          ⟨_, hxCell⟩ (by rw [show s1.reg 5 = Arena.front xs' .nil by simp [s1, sMid, Store.put]]; exact hxTail)
          (by rw [show s1.reg 6 = .ptr y by simp [s1, sMid, Store.put, h6_c]]; exact ⟨rfl, hyCell, hyTail⟩)
          (by simp [s1, sMid, Store.put, h13_c]) (by simp [s1, sMid, Store.put, h6_c])
          stepPick (fun r hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr14 => by
            simp only [s1, sMid, Store.put, Function.update_of_ne hr14, Function.update_of_ne hr5,
              Function.update_of_ne hr8, Function.update_of_ne hr7]
            exact hCmpKeep r hr9 hr10 hr11 hr12 hr14)
      · have ⟨⟨yRow, yRd, _, y1⟩, _⟩ := hyCell
        let sMid := ((sCmp.put 7 (.ptr y)).put 8 (.ptr y)).put 6 (Arena.front ys' .nil)
        let s1 := sMid.put 14 (if Word.ptr x ≠ .nil ∧ Arena.front ys' .nil ≠ .nil then .nil else .scalar 1)
        have hevPick : mergePickHead.exec s = some s1 := by
          have hbr : (Comparison.equal 14 13).target sCmp = some false := by
            simp [Comparison.target, hCmp14, hle, h13_c]
          have hevOps : (ops [.assignment (.copy 6 7), .assignment (.copy 6 8), .read 6 1 6] : SortCode).exec sCmp =
              some sMid := by
            simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h6_c, hCmpH, yRd, y1, sMid]
          have h13_m : sMid.reg 13 = .nil := by simp [sMid, Store.put, h13_c]
          have h5_m : sMid.reg 5 = .ptr x := by simp [sMid, Store.put, h5_c]
          have h6_m : sMid.reg 6 = Arena.front ys' .nil := by simp [sMid, Store.put]
          simp only [mergePickHead, Script.exec, hevCmp, Option.bind_some, hbr,
            Bool.false_eq_true, ↓reduceIte, hevOps, bothNeNil_exec sMid h13_m, h5_m, h6_m, s1]
        have stepPick := ((mergePickHead.sound 14 hevPick).1).mono hcostPick le_rfl
        exact finishAfterPick s1 y (x :: xs') ys' hCmpH
          (by simp [listMerge, hle]) List.perm_middle.symm (by simp; omega)
          (by simp [s1, sMid, Store.put]) (by simp [s1, sMid, Store.put])
          ⟨_, hyCell⟩ (by rw [show s1.reg 5 = .ptr x by simp [s1, sMid, Store.put, h5_c]]; exact ⟨rfl, hxCell, hxTail⟩)
          (by rw [show s1.reg 6 = Arena.front ys' .nil by simp [s1, sMid, Store.put]]; exact hyTail)
          (by simp [s1, sMid, Store.put, h13_c]) (by simp [s1, sMid, Store.put, h5_c])
          stepPick (fun r hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr14 => by
            simp only [s1, sMid, Store.put, Function.update_of_ne hr14, Function.update_of_ne hr6,
              Function.update_of_ne hr8, Function.update_of_ne hr7]
            exact hCmpKeep r hr9 hr10 hr11 hr12 hr14)

/-! #### 4e. `mergePass` and `mergeSort12`: bottom-up width-doubling passes -/

def SortedChunks (pt : ℕ → Point) (w : ℕ) (xs : List ℕ) : Prop :=
  ∀ k : ℕ, (((xs.drop (k * w)).take w).map pt).Pairwise ptLE

theorem SortedChunks.one (pt : ℕ → Point) (xs : List ℕ) : SortedChunks pt 1 xs := by
  intro k
  have hle : ((xs.drop (k * 1)).take 1).length ≤ 1 := by simp
  cases h : (xs.drop (k * 1)).take 1 with
  | nil => simp
  | cons a l =>
    rw [h] at hle
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hl; simp

theorem SortedChunks.drop_two (pt : ℕ → Point) {w : ℕ} {xs : List ℕ}
    (hs : SortedChunks pt w xs) : SortedChunks pt w (xs.drop (2 * w)) := by
  intro k
  rw [List.drop_drop, show 2 * w + k * w = (k + 2) * w by ring]
  exact hs (k + 2)

theorem SortedChunks.combine (pt : ℕ → Point) {w : ℕ} {zs rest : List ℕ}
    (hz : (zs.map pt).Pairwise ptLE)
    (hlen : rest ≠ [] → zs.length = 2 * w)
    (hrest : SortedChunks pt (2 * w) rest) :
    SortedChunks pt (2 * w) (zs ++ rest) := by
  intro k
  cases k with
  | zero =>
    simp only [Nat.zero_mul, List.drop_zero]
    by_cases hne : rest = []
    · subst hne; simp only [List.append_nil]
      exact hz.sublist ((List.take_sublist _ _).map pt)
    · have hl := hlen hne
      rw [List.take_append_of_le_length hl.ge, ← hl, List.take_length]
      exact hz
  | succ k =>
    by_cases hne : rest = []
    · subst hne; simp only [List.append_nil]
      exact hz.sublist (((List.take_sublist _ _).trans (List.drop_sublist _ _)).map pt)
    · have hl := hlen hne
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; nlinarith), List.nil_append,
        show (k + 1) * (2 * w) - zs.length = k * (2 * w) by rw [hl, Nat.add_one_mul]; omega]
      exact hrest k

def passInit : SortCode :=
  .seq (ops [.assignment (.copy 0 2), .assignment (.clear 3), .assignment (.clear 4)])
    (setNeNil 2 13 14)

def passPrep1 : SortCode := ops [.assignment (.copy 2 5), .assignment (.copy 5 9)]
def passPrep2 : SortCode := ops [.assignment (.copy 10 6), .assignment (.copy 6 9)]
def passPrep3 : SortCode := assign (.copy 10 2)

def passAttach : SortCode :=
  .seq (.branch (.equal 4 13)
      (ops [.assignment (.copy 7 3), .assignment (.copy 8 4)])
      (ops [.write 4 1 7, .assignment (.copy 8 4)]))
    (setNeNil 2 13 14)

def passBody : Routine 16 12 :=
  .seq 14 (passPrep1.code 14)
    (.seq 14 splitRun
      (.seq 14 (passPrep2.code 14)
        (.seq 14 splitRun
          (.seq 14 (passPrep3.code 14)
            (.seq 14 mergeTwo (passAttach.code 14))))))

def mergePass : Routine 16 12 :=
  .seq 14 (passInit.code 14)
    (.seq 14 (.repeatWhile (.equal 14 13) 14 passBody)
      ((assign (.copy 3 0) : SortCode).code 14))

private theorem passLoop_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point}
    (acc rem : List ℕ) (w : ℕ) (hw : 1 ≤ w)
    (hnd : (acc ++ rem).Nodup)
    (hdesc : ∀ c ∈ acc ++ rem, desc c ∉ acc ++ rem)
    (hsort_rem : SortedChunks pt w rem)
    (hacc : ListAt s.heap desc pt (s.reg 3) acc)
    (hacc_tail : (acc = [] ∧ s.reg 4 = .nil) ∨ (∃ aLast, acc.getLast? = some aLast ∧ s.reg 4 = .ptr aLast))
    (hrem : ListAt s.heap desc pt (s.reg 2) rem)
    (h1 : s.reg 1 = .scalar (w : ℝ)) (h13 : s.reg 13 = .nil)
    (h14 : s.reg 14 = (if s.reg 2 = .nil then .scalar 1 else .nil)) :
    ∃ t out, (Routine.repeatWhile (.equal 14 13) 14 passBody).Runs s t
        (196 * rem.length + 1) s.size ∧
      OnlyField1 s.heap t.heap (acc ++ rem).toFinset ∧
      out.Perm rem ∧
      SortedChunks pt (2 * w) out ∧
      ListAt t.heap desc pt (t.reg 3) (acc ++ out) ∧
      t.reg 1 = .scalar (w : ℝ) ∧ t.reg 13 = .nil ∧ t.reg 15 = s.reg 15 := by
  suffices hgen : ∀ (n : ℕ) (s : SortMem) (acc rem : List ℕ),
      rem.length ≤ n →
      (acc ++ rem).Nodup →
      (∀ c ∈ acc ++ rem, desc c ∉ acc ++ rem) →
      SortedChunks pt w rem →
      ListAt s.heap desc pt (s.reg 3) acc →
      ((acc = [] ∧ s.reg 4 = .nil) ∨ (∃ aLast, acc.getLast? = some aLast ∧ s.reg 4 = .ptr aLast)) →
      ListAt s.heap desc pt (s.reg 2) rem →
      s.reg 1 = .scalar (w : ℝ) → s.reg 13 = .nil →
      s.reg 14 = (if s.reg 2 = .nil then .scalar 1 else .nil) →
      ∃ t out, (Routine.repeatWhile (.equal 14 13) 14 passBody).Runs s t
          (196 * rem.length + 1) s.size ∧
        OnlyField1 s.heap t.heap (acc ++ rem).toFinset ∧
        out.Perm rem ∧
        SortedChunks pt (2 * w) out ∧
        ListAt t.heap desc pt (t.reg 3) (acc ++ out) ∧
        t.reg 1 = .scalar (w : ℝ) ∧ t.reg 13 = .nil ∧ t.reg 15 = s.reg 15 by
    exact hgen rem.length s acc rem le_rfl hnd hdesc hsort_rem hacc hacc_tail hrem h1 h13 h14
  intro n
  induction n with
  | zero =>
    intro s acc rem hlen _ _ _ hacc _ hrem h1 h13 h14
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have h2 : s.reg 2 = .nil := hrem
    have hstop : (Comparison.equal 14 13).target s = some false := by
      simp [Comparison.target, h14, h2, h13]
    exact ⟨s, [], (Routine.while_done hstop).mono (by simp) le_rfl,
      OnlyField1.refl _ _, .nil, fun _ => by simp, by simpa using hacc, h1, h13, rfl⟩
  | succ n ih =>
    intro s acc rem hlen hnd hdesc hsort_rem hacc hacc_tail hrem h1 h13 h14
    cases rem with
    | nil =>
      have h2 : s.reg 2 = .nil := hrem
      have hstop : (Comparison.equal 14 13).target s = some false := by
        simp [Comparison.target, h14, h2, h13]
      exact ⟨s, [], (Routine.while_done hstop).mono (by simp) le_rfl,
        OnlyField1.refl _ _, .nil, fun _ => by simp, by simpa using hacc, h1, h13, rfl⟩
    | cons r0 rs0 =>
      set rem' := r0 :: rs0
      have h2ptr : s.reg 2 = .ptr r0 := hrem.1
      have hgo : (Comparison.equal 14 13).target s = some true := by
        simp [Comparison.target, h14, h2ptr, h13]
      have hnd_acc_rem := List.nodup_append.mp hnd
      have hnd_rem : rem'.Nodup := hnd_acc_rem.2.1
      have hdis_acc_rem : ∀ a ∈ acc, ∀ b ∈ rem', a ≠ b := hnd_acc_rem.2.2
      have hdesc_rem : ∀ c ∈ rem', desc c ∉ rem' :=
        fun c hc hb => hdesc c (List.mem_append_right _ hc) (List.mem_append_right _ hb)
      -- 1. `passPrep1`: `reg 5 := reg 2; reg 9 := reg 5`
      let s1 := (s.put 5 (s.reg 2)).put 9 (s.reg 2)
      have hev1 : passPrep1.exec s = some s1 := by
        simp [passPrep1, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1]
      have step1 := (passPrep1.sound 14 hev1).1
      -- 2. `splitRun` on `rem'` → `left = rem'.take w`, `rest1 = rem'.drop w`
      obtain ⟨s2, runSp1, hmodSp1, hleft2, hrest1_2, hs2keep⟩ :=
        splitRun_runs s1 rem' w hw hnd_rem hdesc_rem
          (by rw [show s1.reg 9 = s.reg 2 by simp [s1, Store.put]]; exact hrem)
          (by simp [s1, Store.put, h1]) (by simp [s1, Store.put, h13])
      set left := rem'.take w
      set rest1 := rem'.drop w
      have hleft_ne : left ≠ [] := by
        intro heq; have := congrArg List.length heq
        simp only [left, rem', List.length_take, List.length_cons, List.length_nil] at this; omega
      have hsplit1 : left ++ rest1 = rem' := List.take_append_drop w rem'
      have hnd_rest1 : rest1.Nodup := (List.nodup_append.mp (hsplit1.symm ▸ hnd_rem)).2.1
      have hdesc_rest1 : ∀ c ∈ rest1, desc c ∉ rest1 :=
        fun c hc hb => hdesc_rem c (hsplit1 ▸ List.mem_append_right _ hc) (hsplit1 ▸ List.mem_append_right _ hb)
      -- 3. `passPrep2`: `reg 6 := reg 10; reg 9 := reg 6`
      let s3 := (s2.put 6 (s2.reg 10)).put 9 (s2.reg 10)
      have hev3 : passPrep2.exec s2 = some s3 := by
        simp [passPrep2, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s3]
      have step3 := (passPrep2.sound 14 hev3).1
      -- 4. `splitRun` on `rest1` → `right = rest1.take w`, `rem2 = rest1.drop w`
      have hs2_1 : s2.reg 1 = .scalar (w : ℝ) := (hs2keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [s1, Store.put, h1])
      have hs2_13 : s2.reg 13 = .nil := (hs2keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [s1, Store.put, h13])
      obtain ⟨s4, runSp2, hmodSp2, hright4, hrem2_4, hs4keep⟩ :=
        splitRun_runs s3 rest1 w hw hnd_rest1 hdesc_rest1
          (by rw [show s3.reg 9 = s2.reg 10 by simp [s3, Store.put]]; exact hrest1_2)
          (by simp [s3, Store.put, hs2_1]) (by simp [s3, Store.put, hs2_13])
      set right := rest1.take w
      set rem2 := rest1.drop w
      have hsplit2 : right ++ rem2 = rest1 := List.take_append_drop w rest1
      have hsplit12 : (left ++ right) ++ rem2 = rem' := by rw [List.append_assoc, hsplit2, hsplit1]
      have hrem2_eq : rem2 = rem'.drop (2 * w) := by
        simp only [rem2, rest1, List.drop_drop]; rw [two_mul]
      -- 5. `passPrep3`: `reg 2 := reg 10`
      let s5 := s4.put 2 (s4.reg 10)
      have hev5 : passPrep3.exec s4 = some s5 := rfl
      have step5 := (passPrep3.sound 14 hev5).1
      -- 6. `mergeTwo` on `left` (`reg 5`) and `right` (`reg 6`)!
      have hs4_5 : s4.reg 5 = s.reg 2 :=
        (hs4keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by simp only [s3, Store.put, Function.update_of_ne (by decide : (5 : Fin 16) ≠ 9),
                Function.update_of_ne (by decide : (5 : Fin 16) ≠ 6)]
              exact (hs2keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [s1, Store.put]))
      have hs4_6 : s4.reg 6 = s3.reg 9 :=
        (hs4keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [s3, Store.put])
      have hs4_13 : s4.reg 13 = .nil :=
        (hs4keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [s3, Store.put, hs2_13])
      have hdis_lr : ∀ a ∈ left, ∀ b ∈ rest1, a ≠ b := (List.nodup_append.mp (hsplit1.symm ▸ hnd_rem)).2.2
      have hleft4 : ListAt s5.heap desc pt (s5.reg 5) left := by
        have h5 : s5.reg 5 = s1.reg 9 := by simp [s5, Store.put, hs4_5, s1]
        rw [h5]
        exact hleft2.mono_field1 hmodSp2
          (fun c hc => by simp only [List.mem_toFinset]; intro h; exact hdis_lr c hc c h rfl)
          (fun c hc => by simp only [List.mem_toFinset]; intro h
                          exact hdesc_rem c (hsplit1 ▸ List.mem_append_left _ hc) (hsplit1 ▸ List.mem_append_right _ h))
      have hright5 : ListAt s5.heap desc pt (s5.reg 6) right := by
        have h6 : s5.reg 6 = s3.reg 9 := by simp [s5, Store.put, hs4_6]
        rw [h6]; exact hright4
      have hnd_lr : (left ++ right).Nodup := (List.nodup_append.mp (hsplit12.symm ▸ hnd_rem)).1
      have hdesc_lr : ∀ c ∈ left ++ right, desc c ∉ left ++ right :=
        fun c hc hb => hdesc_rem c (hsplit12 ▸ List.mem_append_left _ hc) (hsplit12 ▸ List.mem_append_left _ hb)
      obtain ⟨s6, mLast, runMerge, hmodM, hzs6, hlastZ, hs6_8, hs6keep⟩ :=
        mergeTwo_runs s5 left right hleft_ne hnd_lr hdesc_lr hleft4 hright5 (by simp [s5, Store.put, hs4_13])
      set zs := listMerge pt left right
      have hzs_perm : zs.Perm (left ++ right) := listMerge_perm pt left right
      have hzs_sort : (zs.map pt).Pairwise ptLE := by
        apply listMerge_pairwise
        · simpa [left] using hsort_rem 0
        · simpa [right, rest1] using hsort_rem 1
      have hzs_ne : zs ≠ [] := fun h => hleft_ne (by
        have := hzs_perm.length_eq; simp [h] at this; exact List.eq_nil_of_length_eq_zero (by omega))
      -- Total modification of `s → s6` is within `rem'.toFinset`!
      have hmodS6 : OnlyField1 s.heap s6.heap rem'.toFinset :=
        (hmodSp1).trans
          ((hmodSp2.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact hsplit1 ▸ List.mem_append_right _ hc)).trans
            (hmodM.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact hsplit12 ▸ List.mem_append_left _ hc)))
      -- Registers preserved from `s` to `s6`: `1, 3, 4, 13, 15` (and `2` from `s5`!)
      have hs6_from_s : ∀ r ∈ ([1, 3, 4, 13, 15] : List (Fin 16)), s6.reg r = s.reg r := by
        intro r hr
        have h1' : s6.reg r = s5.reg r := by
          fin_cases hr <;> exact hs6keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h2' : s5.reg r = s4.reg r := by
          fin_cases hr <;> simp [s5, Store.put]
        have h3' : s4.reg r = s3.reg r := by
          fin_cases hr <;> exact hs4keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
        have h4' : s3.reg r = s2.reg r := by
          fin_cases hr <;> simp [s3, Store.put]
        have h5' : s2.reg r = s1.reg r := by
          fin_cases hr <;> exact hs2keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
        have h6' : s1.reg r = s.reg r := by
          fin_cases hr <;> simp [s1, Store.put]
        exact h1'.trans (h2'.trans (h3'.trans (h4'.trans (h5'.trans h6'))))
      have hs6_1 : s6.reg 1 = .scalar (w : ℝ) := (hs6_from_s 1 (by simp)).trans h1
      have hs6_3 : s6.reg 3 = s.reg 3 := hs6_from_s 3 (by simp)
      have hs6_4 : s6.reg 4 = s.reg 4 := hs6_from_s 4 (by simp)
      have hs6_13 : s6.reg 13 = .nil := (hs6_from_s 13 (by simp)).trans h13
      have hs6_15 : s6.reg 15 = s.reg 15 := hs6_from_s 15 (by simp)
      have hs6_2 : s6.reg 2 = s4.reg 10 :=
        (hs6keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by simp [s5, Store.put])
      have hrem2_6 : ListAt s6.heap desc pt (s6.reg 2) rem2 := by
        rw [hs6_2]
        have hdis_lr_rem2 : ∀ a ∈ left ++ right, ∀ b ∈ rem2, a ≠ b :=
          (List.nodup_append.mp (hsplit12.symm ▸ hnd_rem)).2.2
        exact hrem2_4.mono_field1 hmodM
          (fun c hc => by simp only [List.mem_toFinset]; intro h; exact hdis_lr_rem2 c h c hc rfl)
          (fun c hc => by simp only [List.mem_toFinset]; intro h
                          exact hdesc_rem c (hsplit12 ▸ List.mem_append_right _ hc) (hsplit12 ▸ List.mem_append_left _ h))
      -- 7. `passAttach`: attach `(s6.reg 7, s6.reg 8)` (`zs`) onto `(s6.reg 3, s6.reg 4)` (`acc`), set flag `14`
      have hacc6 : ListAt s6.heap desc pt (s6.reg 3) acc := by
        rw [hs6_3]
        exact hacc.mono_field1 hmodS6
          (fun c hc => by simp only [List.mem_toFinset]; intro h; exact hdis_acc_rem c hc c h rfl)
          (fun c hc => by simp only [List.mem_toFinset]; intro h
                          exact hdesc c (List.mem_append_left _ hc) (List.mem_append_right _ h))
      have hattach : ∃ s7, passAttach.exec s6 = some s7 ∧
          OnlyField1 s6.heap s7.heap acc.toFinset ∧
          ListAt s7.heap desc pt (s7.reg 3) (acc ++ zs) ∧
          s7.reg 4 = .ptr mLast ∧
          ListAt s7.heap desc pt (s7.reg 2) rem2 ∧
          s7.reg 1 = .scalar (w : ℝ) ∧ s7.reg 13 = .nil ∧ s7.reg 15 = s.reg 15 ∧
          s7.reg 14 = (if s7.reg 2 = .nil then .scalar 1 else .nil) := by
        rcases hacc_tail with ⟨rfl, hs4nil⟩ | ⟨aLast, haLast, hs4ptr⟩
        · have hbr : (Comparison.equal 4 13).target s6 = some true := by
            simp [Comparison.target, hs6_4, hs4nil, hs6_13]
          let sMid := (s6.put 3 (s6.reg 7)).put 4 (s6.reg 8)
          let s7 := sMid.put 14 (if s6.reg 2 = .nil then .scalar 1 else .nil)
          have hevA : passAttach.exec s6 = some s7 := by
            have h1' : (ops [.assignment (.copy 7 3), .assignment (.copy 8 4)] : SortCode).exec s6 =
                some sMid := by simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, sMid]
            have h13m : sMid.reg 13 = .nil := by simp [sMid, Store.put, hs6_13]
            have h2m : sMid.reg 2 = s6.reg 2 := by simp [sMid, Store.put]
            simp [passAttach, Script.exec, hbr, h1', setNeNil_exec sMid 2 13 14 h13m, h2m, s7]
          refine ⟨s7, hevA, OnlyField1.refl _ _, by simpa [s7, sMid, Store.put] using hzs6,
            by simp [s7, sMid, Store.put, hs6_8], by simpa [s7, sMid, Store.put] using hrem2_6,
            by simp [s7, sMid, Store.put, hs6_1], by simp [s7, sMid, Store.put, hs6_13],
            by simp [s7, sMid, Store.put, hs6_15], by simp [s7, sMid, Store.put]⟩
        · have haLastMem : aLast ∈ acc := List.mem_of_getLast? haLast
          have haLastCell : CellAt s6.heap desc pt aLast .nil := hacc6.last_eq haLast
          have hbr : (Comparison.equal 4 13).target s6 = some false := by
            simp [Comparison.target, hs6_4, hs4ptr, hs6_13]
          have hdescA : desc aLast ≠ aLast := fun eq =>
            hdesc aLast (List.mem_append_left _ haLastMem) (eq.symm ▸ List.mem_append_left _ haLastMem)
          obtain ⟨aRow, aRd, haCell'⟩ := ListAt.cell_update1 haLastCell (w := s6.reg 7) hdescA
          let h7 := s6.heap.insert aLast (Function.update aRow 1 (s6.reg 7))
          let sMid : SortMem := ⟨Function.update s6.reg 4 (s6.reg 8), h7⟩
          let s7 := sMid.put 14 (if s6.reg 2 = .nil then .scalar 1 else .nil)
          have hevA : passAttach.exec s6 = some s7 := by
            have h1' : (ops [.write 4 1 7, .assignment (.copy 8 4)] : SortCode).exec s6 =
                some sMid := by
              simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs6_4, hs4ptr, aRd, h7, sMid]
            have h13m : sMid.reg 13 = .nil := by simp [sMid, hs6_13]
            have h2m : sMid.reg 2 = s6.reg 2 := by simp [sMid]
            simp [passAttach, Script.exec, hbr, h1', setNeNil_exec sMid 2 13 14 h13m, h2m, s7]
          have hmodA : OnlyField1 s6.heap h7 {aLast} :=
            OnlyField1.update1 (Finset.mem_singleton_self aLast) aRd
          have hzs7 : ListAt h7 desc pt (s6.reg 7) zs :=
            hzs6.mono_field1 hmodA
              (fun c hc => by
                simp; intro eq
                exact hdis_acc_rem aLast haLastMem c (hsplit12 ▸ List.mem_append_left _ (hzs_perm.mem_iff.mp hc)) eq.symm)
              (fun c hc => by
                simp; intro eq
                exact hdesc c (List.mem_append_right _ (hsplit12 ▸ List.mem_append_left _ (hzs_perm.mem_iff.mp hc)))
                  (eq ▸ List.mem_append_left _ haLastMem))
          have hrem2_7 : ListAt h7 desc pt (s6.reg 2) rem2 :=
            hrem2_6.mono_field1 hmodA
              (fun c hc => by
                simp; intro eq
                exact hdis_acc_rem aLast haLastMem c (hsplit12 ▸ List.mem_append_right _ hc) eq.symm)
              (fun c hc => by
                simp; intro eq
                exact hdesc c (List.mem_append_right _ (hsplit12 ▸ List.mem_append_right _ hc))
                  (eq ▸ List.mem_append_left _ haLastMem))
          -- Build `ListAt h7 desc pt (s6.reg 3) (acc ++ zs)`
          have hacc_zs : ListAt h7 desc pt (s6.reg 3) (acc ++ zs) := by
            have haux : ∀ (l : List ℕ) (w0 : Word),
                l.Nodup → (∀ c ∈ l, c ∈ acc) →
                ListAt s6.heap desc pt w0 l → l.getLast? = some aLast →
                ListAt h7 desc pt w0 (l ++ zs) := by
              intro l
              induction l with
              | nil => intro _ _ _ _ h; simp at h
              | cons a as ih' =>
                intro w0 hndl hsubl hll hlastl
                cases as with
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlastl
                  subst hlastl
                  have hfrontZ : Arena.front zs .nil = s6.reg 7 := hzs6.front_eq.symm
                  exact ⟨hll.1, hfrontZ.symm ▸ haCell', hfrontZ.symm ▸ hzs7⟩
                | cons b bs =>
                  obtain ⟨haNot, hndas⟩ := List.nodup_cons.mp hndl
                  have hlast' : (b :: bs).getLast? = some aLast := by simpa using hlastl
                  have haNe : a ≠ aLast := fun eq => haNot (eq ▸ List.mem_of_getLast? hlast')
                  have hdaNe : desc a ≠ aLast := fun eq =>
                    hdesc a (List.mem_append_left _ (hsubl a (.head _))) (eq ▸ List.mem_append_left _ haLastMem)
                  obtain ⟨hw0, ⟨⟨ar, ard, a0, a1⟩, ⟨ad, adrd, ad4, ad5⟩⟩, tail_l⟩ := hll
                  exact ⟨hw0,
                    ⟨⟨ar, (hmodA.2.1 a (by simp [haNe])).trans ard, a0, a1⟩,
                     ⟨ad, (hmodA.2.1 (desc a) (by simp [hdaNe])).trans adrd, ad4, ad5⟩⟩,
                    ih' (Arena.front (b :: bs) .nil) hndas (fun c hc => hsubl c (.tail _ hc)) tail_l hlast'⟩
            exact haux acc (s6.reg 3) hnd_acc_rem.1 (fun _ h => h) hacc6 haLast
          refine ⟨s7, hevA, hmodA.mono (by simp [haLastMem]), by simpa [s7, sMid, Store.put] using hacc_zs,
            by simp [s7, sMid, Store.put, hs6_8], by simpa [s7, sMid, Store.put] using hrem2_7,
            by simp [s7, sMid, Store.put, hs6_1], by simp [s7, sMid, Store.put, hs6_13],
            by simp [s7, sMid, Store.put, hs6_15], by simp [s7, sMid, Store.put]⟩
      obtain ⟨s7, hevA, hmodA, hacc7, hs7_4, hrem2_7, hs7_1, hs7_13, hs7_15, hs7_14⟩ := hattach
      have stepA := (passAttach.sound 14 hevA).1
      -- Combine body steps (`passBody`)
      have hbody := Routine.seq_runs 14 step1
        (Routine.seq_runs 14 runSp1
          (Routine.seq_runs 14 step3
            (Routine.seq_runs 14 runSp2
              (Routine.seq_runs 14 step5
                (Routine.seq_runs 14 runMerge stepA)))))
      have hcost1 : passPrep1.cost ≤ 4 := by decide
      have hcost3 : passPrep2.cost ≤ 4 := by decide
      have hcost5 : passPrep3.cost ≤ 2 := by decide
      have hcostA : passAttach.cost ≤ 12 := by decide
      have hlen_split : left.length + right.length + rem2.length = rem'.length := by
        have := congrArg List.length hsplit12
        simp only [List.length_append] at this; exact this
      have hmin1 : min w rem'.length = left.length := by simp [left]
      have hmin2 : min w rest1.length = right.length := by simp [right]
      have hlr_pos : 1 ≤ left.length + right.length := by
        cases hleft : left with
        | nil => exact (hleft_ne hleft).elim
        | cons _ _ => simp; omega
      have hbody_time : passPrep1.cost + 1 + ((16 * min w rem'.length + 24) + 1 +
          (passPrep2.cost + 1 + ((16 * min w rest1.length + 24) + 1 +
            (passPrep3.cost + 1 + ((40 * (left.length + right.length) + 60) + 1 + passAttach.cost))))) ≤
          194 * (left.length + right.length) := by
        rw [hmin1, hmin2]; omega
      have hsz2 : s2.size = s.size := hmodSp1.size_eq
      have hsz4 : s4.size = s.size := (hmodSp2.size_eq).trans hsz2
      have hsz6 : s6.size = s.size := (hmodM.size_eq).trans hsz4
      have hsz7 : s7.size = s.size := (hmodA.size_eq).trans hsz6
      have hsz_body : max s.size (max s1.size (max s2.size (max s3.size (max s4.size (max s5.size s6.size))))) ≤ s.size := by
        have h1s : s1.size = s.size := rfl
        have h3s : s3.size = s2.size := rfl
        have h5s : s5.size = s4.size := rfl
        omega
      -- 8. Recurse on `acc ++ zs` and `rem2`!
      have hperm_all : ((acc ++ zs) ++ rem2).Perm (acc ++ rem') := by
        rw [List.append_assoc, ← hsplit12]
        exact (hzs_perm.append_right rem2).append_left acc
      have hnd7 : ((acc ++ zs) ++ rem2).Nodup := hperm_all.nodup_iff.mpr hnd
      have hdesc7 : ∀ c ∈ (acc ++ zs) ++ rem2, desc c ∉ (acc ++ zs) ++ rem2 :=
        fun c hc hb => hdesc c (hperm_all.mem_iff.mp hc) (hperm_all.mem_iff.mp hb)
      have hlast_acc_zs : (acc ++ zs).getLast? = some mLast := by
        rw [List.getLast?_append_of_ne_nil _ hzs_ne]; exact hlastZ
      obtain ⟨t, out2, runRest, hmodRest, hout2_perm, hout2_sort, htlist, ht1, ht13, ht15⟩ :=
        ih s7 (acc ++ zs) rem2 (by simp only [rem', List.length_cons] at hlen hlen_split; omega)
          hnd7 hdesc7 (hrem2_eq ▸ hsort_rem.drop_two pt) hacc7
          (.inr ⟨mLast, hlast_acc_zs, hs7_4⟩) hrem2_7 hs7_1 hs7_13 hs7_14
      have htot := Routine.while_step hgo (hbody.mono hbody_time hsz_body) runRest
      have hmodS7 : OnlyField1 s.heap s7.heap (acc ++ rem').toFinset :=
        (hmodS6.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact List.mem_append_right _ hc)).trans
          (hmodA.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact List.mem_append_left _ hc))
      have hmodAll : OnlyField1 s.heap t.heap (acc ++ rem').toFinset :=
        hmodS7.trans (hmodRest.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact hperm_all.mem_iff.mp hc))
      have hzs_len_if : out2 ≠ [] → zs.length = 2 * w := by
        intro hne2
        have hrem2_ne : rem2 ≠ [] := fun h => hne2 (hout2_perm.symm.subset |> fun _ => by simpa [h] using hout2_perm)
        have hlt2w : 2 * w < rem'.length := by
          by_contra hle'
          have : rem'.drop (2 * w) = [] := List.drop_eq_nil_iff.mpr (by omega)
          exact hrem2_ne (hrem2_eq.trans this)
        rw [hzs_perm.length_eq, List.length_append]
        have hl1 : left.length = w := by simp [left]; omega
        have hl2 : right.length = w := by simp [right, rest1]; omega
        omega
      refine ⟨t, zs ++ out2, htot.mono (by omega) (by omega),
        hmodAll, (hzs_perm.append hout2_perm).trans (by rw [hsplit12]),
        SortedChunks.combine pt hzs_sort hzs_len_if hout2_sort,
        by rw [← List.append_assoc]; exact htlist, ht1, ht13, ht15.trans hs7_15⟩

theorem mergePass_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs : List ℕ) (w : ℕ)
    (hw : 1 ≤ w) (hnd : xs.Nodup) (hdesc : ∀ c ∈ xs, desc c ∉ xs)
    (hsort : SortedChunks pt w xs)
    (hl : ListAt s.heap desc pt (s.reg 0) xs)
    (h1 : s.reg 1 = .scalar (w : ℝ)) (h13 : s.reg 13 = .nil) :
    ∃ t xs', mergePass.Runs s t (196 * xs.length + 20) s.size ∧
      OnlyField1 s.heap t.heap xs.toFinset ∧
      xs'.Perm xs ∧
      SortedChunks pt (2 * w) xs' ∧
      ListAt t.heap desc pt (t.reg 0) xs' ∧
      t.reg 1 = .scalar (w : ℝ) ∧ t.reg 13 = .nil ∧ t.reg 15 = s.reg 15 := by
  let s1 := ((s.put 2 (s.reg 0)).put 3 .nil).put 4 .nil
  let s2 := s1.put 14 (if s.reg 0 = .nil then .scalar 1 else .nil)
  have hev1 : passInit.exec s = some s2 := by
    have ha : (ops [.assignment (.copy 0 2), .assignment (.clear 3), .assignment (.clear 4)] : SortCode).exec s =
        some s1 := by simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1]
    have h13_1 : s1.reg 13 = .nil := by simp [s1, Store.put, h13]
    have h2_1 : s1.reg 2 = s.reg 0 := by simp [s1, Store.put]
    simp [passInit, Script.exec, ha, setNeNil_exec s1 2 13 14 h13_1, h2_1, s2]
  have step1 := (passInit.sound 14 hev1).1
  have hcost1 : passInit.cost ≤ 10 := by decide
  obtain ⟨m, xs', runLoop, hmod, hperm, hsort', hm3, hm1, hm13, hm15⟩ :=
    passLoop_runs s2 [] xs w hw hnd hdesc hsort (by simp [s2, s1, Store.put]; rfl)
      (.inl ⟨rfl, by simp [s2, s1, Store.put]⟩) (by rw [show s2.reg 2 = s.reg 0 by simp [s2, s1, Store.put]]; exact hl)
      (by simp [s2, s1, Store.put, h1]) (by simp [s2, s1, Store.put, h13])
      (by rw [show s2.reg 2 = s.reg 0 by simp [s2, s1, Store.put]]; rfl)
  let t := m.put 0 (m.reg 3)
  have step3 := ((assign (.copy 3 0) : SortCode).sound 14 (s := m) (t := t) rfl).1
  have hcost3 : (assign (.copy 3 0) : SortCode).cost ≤ 2 := by decide
  have htot := Routine.seq_runs 14 step1 (Routine.seq_runs 14 runLoop step3)
  refine ⟨t, xs', htot.mono (by omega)
      (by simp [s2, s1, Store.size, Store.put, hmod.size_eq]),
    hmod, hperm, hsort', by simpa [t, Store.put] using hm3,
    by simp [t, Store.put, hm1], by simp [t, Store.put, hm13], by simp [t, Store.put, hm15, s2, s1]⟩

def outerBody : Routine 16 12 :=
  .seq 14 mergePass ((assign (.arithmetic .add 1 1 1) : SortCode).code 14)

def mergeSort12 : Routine 16 12 :=
  .seq 14 countLen
    (.seq 14 ((assign (.constant 1 1) : SortCode).code 14)
      (.repeatWhile (.less 1 15) 14 outerBody))

private theorem outerLoop_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs : List ℕ)
    (k : ℕ) (hnd : xs.Nodup) (hdesc : ∀ c ∈ xs, desc c ∉ xs)
    (hsort : SortedChunks pt (2 ^ k) xs)
    (hl : ListAt s.heap desc pt (s.reg 0) xs)
    (h1 : s.reg 1 = .scalar ((2 ^ k : ℕ) : ℝ))
    (h13 : s.reg 13 = .nil) (h15 : s.reg 15 = .scalar (xs.length : ℝ)) :
    let remPasses := Nat.clog 2 xs.length - k
    ∃ t xs', (Routine.repeatWhile (.less 1 15) 14 outerBody).Runs s t
        ((196 * xs.length + 26) * remPasses + 1) s.size ∧
      OnlyField1 s.heap t.heap xs.toFinset ∧
      xs'.Perm xs ∧
      (xs'.map pt).Pairwise ptLE ∧
      ListAt t.heap desc pt (t.reg 0) xs' := by
  suffices hgen : ∀ (m : ℕ) (k : ℕ) (s : SortMem) (xs : List ℕ),
      Nat.clog 2 xs.length - k = m →
      xs.Nodup → (∀ c ∈ xs, desc c ∉ xs) →
      SortedChunks pt (2 ^ k) xs →
      ListAt s.heap desc pt (s.reg 0) xs →
      s.reg 1 = .scalar ((2 ^ k : ℕ) : ℝ) →
      s.reg 13 = .nil → s.reg 15 = .scalar (xs.length : ℝ) →
      ∃ t xs', (Routine.repeatWhile (.less 1 15) 14 outerBody).Runs s t
          ((196 * xs.length + 26) * m + 1) s.size ∧
        OnlyField1 s.heap t.heap xs.toFinset ∧
        xs'.Perm xs ∧
        (xs'.map pt).Pairwise ptLE ∧
        ListAt t.heap desc pt (t.reg 0) xs' by
    exact hgen (Nat.clog 2 xs.length - k) k s xs rfl hnd hdesc hsort hl h1 h13 h15
  intro m
  induction m with
  | zero =>
    intro k s xs hm _ _ hsort hl h1 _ h15
    have hle : xs.length ≤ 2 ^ k := by
      have hk : Nat.clog 2 xs.length ≤ k := by omega
      exact (Nat.le_pow_clog (by decide) xs.length).trans (Nat.pow_le_pow_right (by decide) hk)
    have hnotlt : ¬ ((2 ^ k : ℕ) : ℝ) < (xs.length : ℝ) := by exact_mod_cast (not_lt.mpr hle)
    have hstop : (Comparison.less 1 15).target s = some false := by
      simp only [Comparison.target, h1, h15, decide_eq_false hnotlt]; rfl
    have hpw : (xs.map pt).Pairwise ptLE := by
      have h0 := hsort 0
      simp only [Nat.zero_mul, List.drop_zero, List.take_of_length_le hle] at h0
      exact h0
    exact ⟨s, xs, (Routine.while_done hstop).mono (by simp) le_rfl,
      OnlyField1.refl _ _, .refl _, hpw, hl⟩
  | succ m ih =>
    intro k s xs hm hnd hdesc hsort hl h1 h13 h15
    have hk_lt : k < Nat.clog 2 xs.length := by omega
    have hlt : 2 ^ k < xs.length := by
      by_contra hge
      have hle : xs.length ≤ 2 ^ k := not_lt.mp hge
      have : Nat.clog 2 xs.length ≤ k := Nat.clog_le_of_le_pow hle
      omega
    have hltR : ((2 ^ k : ℕ) : ℝ) < (xs.length : ℝ) := Nat.cast_lt.mpr hlt
    have hgo : (Comparison.less 1 15).target s = some true := by
      simp only [Comparison.target, h1, h15, decide_eq_true hltR]; rfl
    obtain ⟨s1, xs1, runPass, hmod1, hperm1, hsort1, hs1_0, hs1_1, hs1_13, hs1_15⟩ :=
      mergePass_runs s xs (2 ^ k) (Nat.one_le_pow k 2 (by decide)) hnd hdesc hsort hl h1 h13
    let s2 := s1.put 1 (.scalar ((2 ^ (k + 1) : ℕ) : ℝ))
    have hevDbl : (assign (.arithmetic .add 1 1 1) : SortCode).exec s1 = some s2 := by
      simp only [assign, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, hs1_1, s2]
      rw [pow_succ, mul_two, Nat.cast_add]
      rfl
    have stepDbl := ((assign (.arithmetic .add 1 1 1) : SortCode).sound 14 hevDbl).1
    have hcostDbl : (assign (.arithmetic .add 1 1 1) : SortCode).cost ≤ 2 := by decide
    have hbody := Routine.seq_runs 14 runPass stepDbl
    have hnd1 : xs1.Nodup := hperm1.nodup_iff.mpr hnd
    have hdesc1 : ∀ c ∈ xs1, desc c ∉ xs1 :=
      fun c hc hb => hdesc c (hperm1.mem_iff.mp hc) (hperm1.mem_iff.mp hb)
    have hlen1 : xs1.length = xs.length := hperm1.length_eq
    have hsort1' : SortedChunks pt (2 ^ (k + 1)) xs1 := by
      rw [pow_succ, mul_comm]; exact hsort1
    obtain ⟨t, xs2, runRest, hmod2, hperm2, hpw2, ht0⟩ :=
      ih (k + 1) s2 xs1 (by rw [hlen1]; omega) hnd1 hdesc1 hsort1'
        (by simp [s2, Store.put, hs1_0]) (by simp [s2, Store.put])
        (by simp [s2, Store.put, hs1_13]) (by simp [s2, Store.put, hs1_15, h15, hlen1])
    have htot := Routine.while_step hgo hbody runRest
    have hmodAll : OnlyField1 s.heap t.heap xs.toFinset :=
      hmod1.trans (hmod2.mono (by intro c hc; simp only [List.mem_toFinset] at hc ⊢; exact hperm1.mem_iff.mp hc))
    have hsz1 : s1.size = s.size := hmod1.size_eq
    have hsz2 : s2.size = s.size := hsz1
    refine ⟨t, xs2, htot.mono (by rw [hlen1, Nat.mul_succ]; omega) (by omega),
      hmodAll, hperm2.trans hperm1, hpw2, ht0⟩

/-- Main theorem for `mergeSort12`: zero-allocation (`peak = s.size`), in-place
bottom-up linked-list merge sort by `toLex` in `O((n + 1) * logBudget n)` time. -/
theorem mergeSort12_runs (s : SortMem) {desc : ℕ → ℕ} {pt : ℕ → Point} (xs : List ℕ)
    (hnd : xs.Nodup) (hdesc : ∀ c ∈ xs, desc c ∉ xs)
    (hl : ListAt s.heap desc pt (s.reg 0) xs) :
    ∃ t xs', mergeSort12.Runs s t (210 * (xs.length + 1) * logBudget xs.length + 25) s.size ∧
      OnlyField1 s.heap t.heap xs.toFinset ∧
      xs'.Perm xs ∧
      (xs'.map pt).Pairwise ptLE ∧
      ListAt t.heap desc pt (t.reg 0) xs' := by
  obtain ⟨s1, runCnt, hs1h, hs1_15, hs1_13, hs1_0⟩ := countLen_runs s xs hl
  let s2 := s1.put 1 (.scalar ((2 ^ 0 : ℕ) : ℝ))
  have step1 := ((assign (.constant 1 1) : SortCode).sound 14 (s := s1) (t := s2) (by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, s2])).1
  have hcost1 : (assign (.constant 1 1) : SortCode).cost ≤ 2 := by decide
  obtain ⟨t, xs', runLoop, hmod, hperm, hpw, ht0⟩ :=
    outerLoop_runs s2 xs 0 hnd hdesc (SortedChunks.one pt xs)
      (by rw [show s2.reg 0 = s.reg 0 by simp [s2, Store.put, hs1_0], show s2.heap = s.heap from hs1h]; exact hl)
      (by simp [s2, Store.put])
      (by simp [s2, Store.put, hs1_13]) (by simp [s2, Store.put, hs1_15])
  have htot := Routine.seq_runs 14 runCnt (Routine.seq_runs 14 step1 runLoop)
  have hclog_le : Nat.clog 2 xs.length ≤ logBudget xs.length := by
    have := Nat.clog_monotone 2 (Nat.le_succ xs.length)
    rw [Nat.succ_eq_add_one] at this
    unfold logBudget; omega
  have h1_le : 1 ≤ logBudget xs.length := Nat.le_add_right 1 _
  have htime : 10 * xs.length + 14 + 1 + ((assign (.constant 1 1) : SortCode).cost + 1 +
      ((196 * xs.length + 26) * (Nat.clog 2 xs.length - 0) + 1)) ≤
      210 * (xs.length + 1) * logBudget xs.length + 25 := by
    simp only [Nat.sub_zero]
    have hmul : (196 * xs.length + 26) * Nat.clog 2 xs.length ≤
        (196 * xs.length + 26) * logBudget xs.length := Nat.mul_le_mul_left _ hclog_le
    nlinarith only [hmul, h1_le, hcost1]
  refine ⟨t, xs', htot.mono htime
      (by simp [s2, Store.size, Store.put, hs1h]),
    hs1h ▸ hmod, hperm, hpw, ht0⟩

end DCH.Unified.Bootstrap.CostShadow

module

public import DCH.Kinetic.Delete

/-! The single block returned after pairwise primary joins represents exactly
the disjoint inputs and has their total historical weight. This is the
group operation used by the base-g carry. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

def blockUnion {K} (P : Primary K) : List K → Finset Point
  | [] => ∅
  | a::xs => P.lines a ∪ blockUnion P xs

theorem mem_blockUnion {K} (P : Primary K) (xs : List K) (p : Point) :
    p ∈ blockUnion P xs ↔ ∃ k ∈ xs, p ∈ P.lines k := by
  induction xs with
  | nil => simp [blockUnion]
  | cons k xs ih => simp [blockUnion,ih]

def Apart {K} (P : Primary K) (ks : List K) := ks.Pairwise (fun a b => Disjoint (P.lines a) (P.lines b))

theorem pairs_union {K} (P : Primary K) (xs : List K) (apart : Apart P xs) :
    let ys := (pairs P.join xs).ret
    Apart P ys ∧ blockUnion P ys = blockUnion P xs := by
  match xs with
  | [] => exact ⟨apart,rfl⟩
  | [x] => exact ⟨apart,rfl⟩
  | x::y::tail =>
    obtain ⟨hx,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨hy,tt⟩ := List.pairwise_cons.mp rest
    obtain ⟨it,ie⟩ := pairs_union P tail tt
    have hxy := P.join_set x y (hx _ (by simp))
    refine ⟨List.pairwise_cons.mpr ⟨?_,it⟩,?_⟩
    · intro b hb
      rw [hxy,Finset.disjoint_union_left]
      have src (p : Point) (hp : p ∈ P.lines b) : ∃ v ∈ tail, p ∈ P.lines v := by
        apply (mem_blockUnion P tail p).1; rw [←ie]; exact (mem_blockUnion ..).2 ⟨b,hb,hp⟩
      constructor
      · apply Finset.disjoint_left.mpr; intro p hp hb'
        obtain ⟨v,hv,hm⟩ := src p hb'; exact Finset.disjoint_left.mp (hx v (by simp [hv])) hp hm
      · apply Finset.disjoint_left.mpr; intro p hp hb'
        obtain ⟨v,hv,hm⟩ := src p hb'; exact Finset.disjoint_left.mp (hy v hv) hp hm
    · simp only [pairs,blockUnion,hxy,ie,Finset.union_assoc]

theorem rounds_union {K} (P : Primary K) (p : ℕ) (xs : List K) (apart : Apart P xs) :
    blockUnion P (joinRounds P.join xs p).ret = blockUnion P xs := by
  induction p generalizing xs with
  | zero => rfl
  | succ p ih => exact (ih _ (pairs_union P xs apart).1).trans (pairs_union P xs apart).2

theorem rounds_short {K} (P : Primary K) (p : ℕ) (xs : List K) (cap : xs.length ≤ 2^p) :
    (joinRounds P.join xs p).ret.length ≤ 1 := by
  induction p generalizing xs with
  | zero => simpa [joinRounds] using cap
  | succ p ih =>
    apply ih; rw [pairs_len]; rw [pow_succ] at cap; omega

def group {K} (P : Primary K) (xs : List K) : TimeM ℕ K :=
  let rounds := joinRounds P.join xs (Nat.clog 2 xs.length)
  ⟨rounds.ret.headD P.empty,rounds.time+1⟩

theorem group_weight {K} (P : Primary K) (xs : List K) :
    P.weight (group P xs).ret = (xs.map P.weight).sum := by
  let p := Nat.clog 2 xs.length
  let rs := joinRounds P.join xs p
  have one : rs.ret.length ≤ 1 := rounds_short P p xs (Nat.le_pow_clog (by decide) _)
  have wm : massOf P.weight rs.ret = massOf P.weight xs :=
    (rounds_cost P.join P.weight P.bank P.factor P.join_weight P.join_cost p xs).1
  change P.weight (rs.ret.headD P.empty) = _
  cases he : rs.ret with
  | nil => simpa [massOf,he,P.empty_weight] using wm
  | cons a l =>
    have e : l = [] := (by simpa [he] using one)
    simpa [massOf,he,e] using wm

theorem group_union {K} (P : Primary K) (xs : List K) (apart : Apart P xs) :
    P.lines (group P xs).ret = blockUnion P xs := by
  let p := Nat.clog 2 xs.length
  let rs := joinRounds P.join xs p
  have one : rs.ret.length ≤ 1 := rounds_short P p xs (Nat.le_pow_clog (by decide) _)
  have un : blockUnion P rs.ret = blockUnion P xs := rounds_union P p xs apart
  change P.lines (rs.ret.headD P.empty) = _
  cases he : rs.ret with
  | nil => simpa [blockUnion,he,P.empty_set] using un
  | cons a l =>
    have e : l = [] := (by simpa [he] using one)
    simpa [blockUnion,he,e] using un

theorem group_budget {K} (P : Primary K) (xs : List K) :
    (group P xs).time + P.bank (group P xs).ret ≤ massOf P.bank xs +
      (Nat.clog 2 xs.length)*(P.factor*massOf P.weight xs+xs.length)+1 := by
  let p := Nat.clog 2 xs.length
  let rs := joinRounds P.join xs p
  have one : rs.ret.length ≤ 1 := rounds_short P p xs (Nat.le_pow_clog (by decide) _)
  have cost := (rounds_cost P.join P.weight P.bank P.factor P.join_weight P.join_cost p xs).2
  change rs.time + massOf P.bank rs.ret ≤ _ at cost
  change rs.time+1 + P.bank (rs.ret.headD P.empty) ≤ _
  cases he : rs.ret with
  | nil => simp [massOf,he,P.empty_bank] at cost ⊢; omega
  | cons x l =>
    have e : l = [] := (by simpa [he] using one)
    simp [massOf,he,e,p] at cost ⊢; omega

end DCH.Kinetic

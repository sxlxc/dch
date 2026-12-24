module

public import DCH.Kinetic.JoinGroup

/-! Observable effects of the base-g carry: the previous blocks consumed
by the carry, the single entering block, and the surviving untouched suffix.
This form permits updating the secondary without visiting unaffected ranks. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

structure Inserted (K : Type) where
  buckets : Buckets K
  retired : List K
  entry : K
  time : ℕ

def carry {K} (P : Primary K) (g : ℕ) (x : K) : Buckets K → Inserted K
  | [] => ⟨[[x]],[],x,1⟩
  | b :: bs =>
    if b.length+1 < g then ⟨(x::b)::bs,[],x,b.length+2⟩
    else
      let joined := group P (x::b)
      let tail := carry P g joined.ret bs
      ⟨[]::tail.buckets,b++tail.retired,tail.entry,joined.time+tail.time+2*b.length+2⟩

theorem carry_buckets {K} (P : Primary K) (g : ℕ) (x : K) (bs : Buckets K) :
    (carry P g x bs).buckets = push g (fun xs => (group P xs).ret) x bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp only [carry,push,List.length_cons]; split <;> simp [ih]

theorem carry_partition {K} (P : Primary K) (g : ℕ) (x : K) (bs : Buckets K) :
    let r := carry P g x bs
    ∃ after, bs.flatten = r.retired ++ after ∧ r.buckets.flatten = r.entry :: after := by
  induction bs generalizing x with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons b bs ih =>
    by_cases hn : b.length+1 < g
    · exact ⟨b++bs.flatten,by simp [carry,hn],by simp [carry,hn]⟩
    · obtain ⟨post,hpre,hpost⟩ := ih (group P (x::b)).ret
      exact ⟨post,by simp [carry,hn,hpre,List.append_assoc],by simpa [carry,hn] using hpost⟩

theorem union_append {K} (P : Primary K) (xs ys : List K) :
    blockUnion P (xs++ys) = blockUnion P xs ∪ blockUnion P ys := by
  induction xs with
  | nil => simp [blockUnion]
  | cons k xs ih => simp [blockUnion,ih,Finset.union_assoc]

theorem carry_entry {K} (P : Primary K) (g : ℕ) (x : K) (bs : Buckets K)
    (separate : Apart P (x :: bs.flatten)) :
    let r := carry P g x bs
    P.lines r.entry = P.lines x ∪ blockUnion P r.retired ∧
      P.weight r.entry = P.weight x + massOf P.weight r.retired := by
  induction bs generalizing x with
  | nil => simp [carry,blockUnion,massOf]
  | cons b bs ih =>
    by_cases hn : b.length+1 < g
    · simp [carry,hn,blockUnion,massOf]
    · have sep : Apart P ((x::b) ++ bs.flatten) := separate
      obtain ⟨left,right,cross⟩ := List.pairwise_append.mp sep
      let k := (group P (x::b)).ret
      have lines : P.lines k = P.lines x ∪ blockUnion P b := group_union P _ left
      have wt : P.weight k = P.weight x+massOf P.weight b := group_weight P _
      have nonoverlap : Apart P (k::bs.flatten) := by
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_,right⟩
        rw [show P.lines k = blockUnion P (x::b) from group_union P _ left]
        apply Finset.disjoint_left.mpr
        intro p hp hz'
        obtain ⟨a,ha,hh⟩ := (mem_blockUnion ..).1 hp
        exact Finset.disjoint_left.mp (cross a ha z hz) hh hz'
      obtain ⟨sh,sw⟩ := ih k nonoverlap
      change P.lines (carry P g x (b::bs)).entry = _ ∧ _
      simp only [carry,hn,ite_false]
      change P.lines (carry P g k bs).entry = _ ∧ P.weight (carry P g k bs).entry = _
      rw [sh,sw,lines,wt,union_append]
      simp [massOf,Finset.union_assoc,Nat.add_assoc,k]

theorem carry_live {K} (P : Primary K) (g : ℕ) (x : K) (bs : Buckets K)
    (separate : Apart P (x :: bs.flatten)) :
    blockUnion P (carry P g x bs).buckets.flatten = P.lines x ∪ blockUnion P bs.flatten ∧
      Apart P (carry P g x bs).buckets.flatten := by
  obtain ⟨after,prior,final⟩ := carry_partition P g x bs
  obtain ⟨first,_⟩ := carry_entry P g x bs separate
  rw [final]
  rw [prior] at separate ⊢
  have sep : Apart P ((x::(carry P g x bs).retired)++after) := separate
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp sep
  refine ⟨by simp [blockUnion,first,union_append,Finset.union_assoc],List.pairwise_cons.mpr ⟨?_,tail⟩⟩
  intro k hk; rw [first]
  apply Finset.disjoint_left.mpr
  intro p hp hpk
  obtain ⟨a,ha,hm⟩ := (mem_blockUnion P (x::(carry P g x bs).retired) p).1 hp
  exact Finset.disjoint_left.mp (cross a ha k hk) hm hpk

end DCH.Kinetic

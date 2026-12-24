module

public import DCH.Kinetic.Install

/-! The insertion carry reads block stores only from the ranks it consumes.
The stack of vacant tournament leaves supplies the final slot, with every
retired leaf immediately available for reuse. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament

structure Plan (ι : Type) where
  retired : List ι
  levels : ℕ
  first : List ι
  tail : Buckets ι

def plan {ι} (g : ℕ) : Buckets ι → Plan ι
  | [] => ⟨[],0,[],[]⟩
  | b::bs =>
    if b.length+1 < g then ⟨[],0,b,bs⟩
    else let p := plan g bs; ⟨b++p.retired,p.levels+1,p.first,p.tail⟩

def Plan.finish {ι} (p : Plan ι) (i : ι) : Buckets ι := List.replicate p.levels [] ++ (i::p.first)::p.tail

theorem plan_partition {ι} (g : ℕ) (bs : Buckets ι) :
    let p := plan g bs
    bs.flatten = p.retired ++ p.first ++ p.tail.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [plan,List.flatten_cons]; split <;> simp [ih,List.append_assoc]

theorem flatten_finish {ι} (p : Plan ι) (i : ι) :
    (p.finish i).flatten = i::(p.first++p.tail.flatten) := by
  simp [Plan.finish]

def rankData {ι K} (get : ι → K) (bs : Buckets ι) := bs.map (fun b => b.map get)

theorem plan_retired {ι K} (P : Primary K) (g : ℕ) (get : ι → K) (x : K) (bs : Buckets ι) :
    (plan g bs).retired.map get = (carry P g x (rankData get bs)).retired := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [rankData,List.map_cons,plan,carry,List.length_map]
    split
    · simp
    · rw [List.map_append]; exact congrArg ((b.map get)++·) (ih _)

theorem plan_shape {ι K} (P : Primary K) (g : ℕ) (get : ι → K) (x : K) (bs : Buckets ι) (addr : ι) :
    ((plan g bs).finish addr).map List.length =
      (carry P g x (rankData get bs)).buckets.map List.length := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [rankData,List.map_cons,plan,carry,List.length_map]
    split
    · simp [Plan.finish,Function.comp_def]
    · simpa [Plan.finish,List.replicate_succ,rankData] using congrArg (0::·) (ih (group P (x::b.map get)).ret)

theorem plan_available {ι} [DecidableEq ι] (g : ℕ) (bs : Buckets ι) (avail : List ι) (i : ι)
    (capacity : ((plan g bs).finish i).flatten.length ≤ bs.flatten.length + avail.length) :
    (plan g bs).retired ++ avail ≠ [] := by
  have shape := plan_partition g bs
  have done := flatten_finish (plan g bs) i
  have eq := congrArg List.length shape
  rw [done,List.length_cons] at capacity
  simp only [List.length_append] at *
  intro he
  have hz := congrArg List.length he
  simp only [List.length_append,List.length_nil] at hz
  omega

end DCH.Kinetic

module

public import DCH.IntervalTree.Forced
import Mathlib.Tactic

/-! Equally spaced barrier ranks (§3.6.3). Compile each block promotion
to a witness update and an optional barrier. This derives the two rank
hypotheses of the coin bound directly from the epoch height cap. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Ledger
open Finset

inductive Update
  | promote (old : List Point) (block hidden : Finset Point)
  | remove (p : Point)
  | force (p : Point)

/-- k is the common new rank of the promoted lines. -/
def Update.events (stride k : ℕ) : Update → List Event
  | .promote old B H =>
    .promote old B H :: (if k % stride = 0 then [.barrier B] else [])
  | .remove p => [.erase p]
  | .force p => [.forced p]

def Update.ranks (r : Point → ℕ) : Update → Point → ℕ
  | .promote _ B _, q => r q + (if q ∈ B then 1 else 0)
  | _, q => r q

/-- Insertion handles are unique in the epoch and start at rank zero.
Every promoted line is a member of the block of the advertised new rank. -/
def Update.valid (r : Point → ℕ) (h k : ℕ) : Update → Prop
  | .promote old B _ => old.Nodup ∧ (∀ q ∈ old, q ∈ B) ∧ ∀ q ∈ B, r q + 1 = k ∧ k ≤ h
  | _ => True

def compile (stride : ℕ) (xs : List (ℕ × Update)) : List Event :=
  xs.flatMap fun (k,u) => u.events stride k

@[simp] theorem compile_cons (d k : ℕ) (u : Update) (xs : List (ℕ × Update)) :
    compile d ((k,u)::xs) = u.events d k ++ compile d xs := rfl

def EndRanks (r : Point → ℕ) : List (ℕ × Update) → Point → ℕ
  | [] => r
  | (_,u)::us => EndRanks (u.ranks r) us

def Scheduled (h : ℕ) (r : Point → ℕ) : List (ℕ × Update) → Prop
  | [] => True
  | (k,u)::us => u.valid r h k ∧ Scheduled h (u.ranks r) us

private theorem div_step (n d : ℕ) (pos : 0 < d) :
    (n+1)/d = n/d + (if (n+1)%d = 0 then 1 else 0) ∧
    ((n+1)%d ≠ 0 → (n+1)%d = n%d+1) := by
  have hN := Nat.mod_add_div n d
  have small := Nat.mod_lt n pos
  by_cases h : n%d+1 = d
  · have e : n+1 = d*(n/d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    simp [e,pos.ne']
  · have e : n+1 = n%d+1 + d*(n/d) := by omega
    have less : n%d+1 < d := by omega
    rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,Nat.mod_eq_of_lt less,Nat.div_eq_of_lt less]
    simp

theorem interval_schedule (h : ℕ) (r : Point → ℕ) (xs : List (ℕ × Update))
    (stride : ℕ) (pos : 0 < stride) (capped : ∀ q, r q ≤ h) (ok : Scheduled h r xs) :
    Ranked stride (fun q => r q % stride) (compile stride xs) ∧
      (∀ q, EndRanks r xs q ≤ h) ∧
      ∀ q, (((compile stride xs).map eventsFor).flatten).count q + r q / stride =
        EndRanks r xs q / stride := by
  induction xs generalizing r with
  | nil => simp [compile,Ranked,EndRanks,capped]
  | cons head us ih =>
    obtain ⟨k,u⟩ := head
    obtain ⟨one,rest⟩ := ok
    have after : ∀ q, u.ranks r q ≤ h := by
      intro q
      cases u with
      | promote old B H =>
        by_cases hq : q ∈ B
        · simpa [Update.ranks,hq,(one.2.2 q hq).1] using (one.2.2 q hq).2
        · simpa [Update.ranks,hq] using capped q
      | _ => exact capped q
    obtain ⟨rank,bound,count⟩ := ih (u.ranks r) after rest
    refine ⟨?_,bound,?_⟩
    · cases u with
      | remove p =>
        refine ⟨trivial,?_,rank⟩
        intro w _
        exact (Nat.mod_lt _ pos).le
      | force p => exact ⟨trivial,by simp,rank⟩
      | promote old B H =>
        obtain ⟨nd,inside,levels⟩ := one
        have vp : (Event.promote old B H).validEnvelope := ⟨nd,inside⟩
        by_cases barrier : k%stride = 0
        · simp only [compile_cons,Update.events,barrier,ite_true,List.cons_append,List.nil_append]
          refine ⟨vp,by simp,by trivial,by simp,?_⟩
          convert rank using 1
          funext q
          by_cases hq : q ∈ B <;> simp [Event.age,Update.ranks,hq]
          rw [(levels q hq).1,barrier]
        · simp only [compile_cons,Update.events,barrier,ite_false,List.cons_append,List.nil_append]
          refine ⟨vp,by simp,?_⟩
          convert rank using 1
          funext q
          by_cases hq : q ∈ B <;> simp [Event.age,Update.ranks,hq]
          exact ((div_step (r q) stride pos).2 (by rwa [(levels q hq).1])).symm
    · intro q
      specialize count q
      rw [compile_cons]
      change _ = EndRanks (u.ranks r) us q / stride
      cases u with
      | promote old B H =>
        by_cases incl : q ∈ B
        · have eq := (one.2.2 q incl).1
          have inc := (div_step (r q) stride pos).1
          rw [eq] at inc
          have card : B.toList.count q = 1 :=
            List.count_eq_one_of_mem B.nodup_toList (Finset.mem_toList.mpr incl)
          have rankQ : (Update.promote old B H).ranks r q = k := by simp [Update.ranks,incl,eq]
          rw [rankQ] at count
          by_cases hit : k%stride = 0 <;> simp [Update.events,eventsFor,hit,card] <;>
            simp [hit] at inc <;> omega
        · have card : B.toList.count q = 0 := List.count_eq_zero.mpr (by simpa using incl)
          have rankQ : (Update.promote old B H).ranks r q = r q := by simp [Update.ranks,incl]
          rw [rankQ] at count
          by_cases hit : k%stride = 0 <;> simpa [Update.events,eventsFor,hit,card] using count
      | _ => simpa [Update.events,eventsFor,Update.ranks] using count

/-- With stride floor(h/(b+1))+1, every handle receives at most b barrier
deposits over its lifetime. No divisibility of the height is required. -/
theorem scheduled_forced_moves (h b : ℕ) (U : Finset Point) (xs : List (ℕ × Update))
    (schedule : Scheduled h (fun _ => 0) xs)
    (allHandles : ∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ U)
    (legal : Event.checked ⟨∅,∅⟩ (compile (h/(b+1)+1) xs)) :
    let es := compile (h/(b+1)+1) xs
    (es.map Event.cost).sum ≤ U.card*b + 2*(h/(b+1)+1)*deletions es := by
  let stride := h/(b+1)+1
  obtain ⟨rank,cap,count⟩ := interval_schedule h (fun _ => 0) xs stride (Nat.succ_pos _) (by simp) schedule
  apply forced_moves _ U b h legal (by simpa [stride] using rank)
  · intro e he q hq
    obtain ⟨⟨k,u⟩,hm,ev⟩ := List.mem_flatMap.mp he
    cases u with
    | promote old B H =>
      by_cases yes : k%stride = 0
      · change e ∈ (Update.promote old B H).events stride k at ev
        simp only [Update.events,yes,ite_true,List.mem_cons,List.not_mem_nil,or_false] at ev
        rcases ev with rfl|rfl
        · simp [eventsFor] at hq
        · exact allHandles _ _ _ _ hm (by simpa [eventsFor] using hq)
      · change e ∈ (Update.promote old B H).events stride k at ev
        simp [Update.events,yes] at ev
        simp [ev,eventsFor] at hq
    | remove p => simp [Update.events] at ev; simp [ev,eventsFor] at hq
    | force p => simp [Update.events] at ev; simp [ev,eventsFor] at hq
  · intro q _
    have lt : h < (b+1)*stride := by
      simpa [stride,Nat.mul_comm] using Nat.lt_mul_div_succ h (Nat.succ_pos b)
    have hb := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ((cap q).trans_lt lt)
    change EndRanks (fun _ => 0) xs q / stride < b+1 at hb
    have eq := count q
    simp only [Nat.zero_div,Nat.add_zero] at eq
    change (((compile stride xs).map eventsFor).flatten).count q ≤ b
    omega

end DCH.IntervalTree.Ledger

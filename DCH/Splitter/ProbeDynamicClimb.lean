module

public import DCH.Splitter.ProbeDynamicBudget
import Mathlib.Tactic

/-! A bounded fringe search crosses at most two short digits on each level, then descends at most one binary block. The cap tracks a lower bound on the covered prefix if the search ran out of levels. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def cap (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => w+cap (w+w) k

theorem cap_eq (w k : ℕ) : cap w k+w=w*2^k := by
  induction k generalizing w with
  | zero => simp [cap]
  | succ k ih =>
    rw [cap,Nat.add_comm w,Nat.add_assoc,ih,Nat.add_mul,pow_succ,Nat.mul_two,Nat.mul_add]

def climb (d : Bool) (test : α → Bool) : {h : ℕ} → ℕ → ℕ → Tower α h → Result
  | _,0,_,_ => ⟨0,false,1⟩
  | _,_+1,_,.empty => ⟨0,true,1⟩
  | _,_+1,w,.single b => scan d test w [b]
  | _,k+1,w,.tier l r m =>
    follow (scan d test w (side d l r).rows) fun _ =>
      follow (climb d test k (w+w) m) fun _ => scan d test w (side (!d) l r).rows.reverse

theorem climb_join (d : Bool) (test : α → Bool) (k w : ℕ)
    (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    climb d test (k+1) w (join d l r m)=
      follow (scan d test w l.rows) fun _ =>
      follow (climb d test k (w+w) m) fun _ => scan d test w r.rows.reverse := by
  cases d <;> rw [join] <;> simp only [Bool.false_eq_true,↓reduceIte,climb] <;> rfl

theorem Seen.lower {x : Result} {n l a k : ℕ} (ok : Seen x n l a (h+1) k) :
    Seen x n l a h (k+1) := by
  refine ⟨ok.small,ok.done,ok.stop,?_⟩
  have := ok.work
  split_ifs at * <;> omega

theorem climb_spec {test : α → Bool} {d : Bool} {t : Tower α h} {n : ℕ}
    (ok : Prefix test (values d t) n) (k : ℕ) :
    Seen (climb d test k (2^h) t) n (values d t).length (cap (2^h) k) h (12*k+5) := by
  induction k generalizing n h with
  | zero =>
    rw [climb,cap]
    exact ⟨Nat.zero_le _,by simp,fun _ => Or.inr (Nat.zero_le _),by simp;omega⟩
  | succ k ih =>
    cases t with
    | empty =>
      rw [climb]
      exact ⟨Nat.zero_le _,fun _ => rfl,fun nf => (nf rfl).elim,by simp⟩
    | single b =>
      rw [climb]
      change Prefix test ([b].flatMap (Block.values d)) n at ok
      exact (scan_seen ok (by simp) (cap (2^_) (k+1))).weaken le_rfl (by omega) le_rfl
    | @tier h u v m =>
      rw [tier_eq d u v m,values_join] at ok
      rw [tier_eq d u v m,climb_join,values_join,List.length_append,List.length_append,
        ←Nat.mul_two,←pow_succ]
      let l := side d u v
      let r := side (!d) u v
      have left := scan_seen ok.parts.1 l.small.2 (cap (2^h) (k+1))
      have mid := (ih ok.parts.2.parts.1).lower
      have right := scan_seen ok.parts.2.parts.2 (by rw [List.length_reverse];exact r.small.2)
        (cap (2^(h+1)) k)
      have tail := outer_seen (next := fun _ => scan d test (2^h) r.rows.reverse)
        mid right le_rfl (Nat.le_add_left ..)
      have sum : cap (2^h) (k+1)≤(l.rows.flatMap (Block.values d)).length+cap (2^(h+1)) k := by
        rw [cap,widths,←Nat.mul_two,←pow_succ]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ l.small.1) _
      exact (outer_seen (next := fun _ => follow (climb d test k (2^(h+1)) m)
        (fun _ => scan d test (2^h) r.rows.reverse)) left tail le_rfl sum).weaken
          le_rfl (by omega) le_rfl

end Dynamic

end DCH.OracleArray.ProbeTree.Junction

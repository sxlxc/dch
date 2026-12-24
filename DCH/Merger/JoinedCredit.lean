module

public import DCH.Merger.JoinedStreak
public import DCH.SplitArray
import Mathlib.Tactic

/-! Account for the two retained opening splitters when reverse streaks
join. The special query transfers only intervening fresh records. Its bank
pays the two inclusive output slices if it splits and is retained exactly
across a suspension. -/

@[expose] public section
noncomputable section
namespace DCH.SplitterJoin
open ProtectedSearch
variable {α : Type*} {xs : List α}

theorem extend_potential (a n : ℕ) : SplitArray.potential (a+n)≤SplitArray.potential a+3*n := by
  have log_ := FingerTree.log2_mono_of_le (Nat.le_add_right a n)
  have := Nat.log2_le_self a
  have := Nat.log2_le_self (a+n)
  unfold SplitArray.potential
  omega

theorem Blocks.advance_right (n : ℕ) (b : Blocks α) : (b.advance n).right=b.right := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l,f,r⟩ := b
    cases f with
    | nil => rfl
    | cons x xs => exact ih ⟨l.pushRight x,xs,r⟩

def blockPotential (b : Blocks α) := SplitArray.potential b.left.size+SplitArray.potential b.right.size+6*b.fresh.length

def replyPotential : Reply xs → ℕ
  | .suspended s => blockPotential s.blocks
  | .split l _ r => SplitArray.potential l.size+SplitArray.potential r.size

theorem finish_potential (b : Blocks α) (member : b.items=xs) (i : ℕ) (real_ : 0 < i ∧ i ≤ xs.length)
    (place : i=b.left.size ∨ i=b.left.size+1) :
    replyPotential (finish b member i real_ place) ≤ SplitArray.potential b.left.size+SplitArray.potential b.right.size+3*(b.fresh.length+1) := by
  let ans := finish b member i real_ place
  have at_ := finish_ok b member i real_ place
  change SplitAt i ans at at_
  change replyPotential ans≤_
  cases h : ans with
  | suspended n => rw [h] at at_; exact at_.elim
  | split l p r =>
    rw [h] at at_
    obtain ⟨L,R,eq,hi,hl,hr⟩ := at_
    have len : b.left.size+b.fresh.length+b.right.size=L.length+1+R.length := by
      have n := congrArg List.length (member.trans eq)
      simp only [Blocks.items,List.length_append,List.length_cons,← b.left.size_ok,← b.right.size_ok] at n
      omega
    have llen : l.size=i := by simp [l.size_ok,hl,hi]
    have rlen : r.size=R.length+1 := by simp [r.size_ok,hr]
    rcases place with fixed|fixed
    · have sizes : r.size=b.right.size+(b.fresh.length+1) := by omega
      change SplitArray.potential l.size+SplitArray.potential r.size≤_
      rw [llen,fixed,sizes]
      have := extend_potential b.right.size (b.fresh.length+1)
      omega
    · have sizes : r.size=b.right.size+b.fresh.length := by omega
      change SplitArray.potential l.size+SplitArray.potential r.size≤_
      rw [llen,fixed,sizes]
      have := extend_potential b.right.size b.fresh.length
      have := extend_potential b.left.size 1
      omega

theorem split_potential (s : Closed xs) (c : ProtectedColoring xs.length) (hm : s.colors.Shrinks c) :
    let run := (s.split c hm).val
    run.inspections+run.transfers+replyPotential run.reply≤blockPotential s.blocks+6 := by
  let valid := s.valid.shrinks hm
  let q := query c s.blocks.left.size s.stop valid
  have corr := query_correct valid
  have finger : q.finger=s.blocks.left.size+q.transfers := corr.1
  have stop : q.finger≤s.stop := corr.2.1
  have end_ := s.stop_ok
  have touched : q.transfers≤s.blocks.fresh.length := by omega
  let b := s.blocks.advance q.transfers
  have info := Blocks.advance_ok q.transfers s.blocks touched
  have after_ : b.right=s.blocks.right := Blocks.advance_right ..
  have front : SplitArray.potential b.left.size≤SplitArray.potential s.blocks.left.size+3*q.transfers := info.2.1 ▸ extend_potential _ _
  have back : SplitArray.potential b.right.size=SplitArray.potential s.blocks.right.size := after_ ▸ rfl
  have fresh : b.fresh.length=s.blocks.fresh.length-q.transfers := info.2.2
  have len_ : s.stop-q.finger=b.fresh.length := by omega
  unfold Closed.split
  dsimp only
  split
  · rename_i i chosen
    have outcome : q.outcome = .found i := chosen
    have out : match q.outcome with
      | .found j => c.Uncolored j ∧ (j = q.finger ∨ j = q.finger+1)
      | .suspended => Valid c q.finger s.stop ∧ ∀ j, ¬ c.Uncolored j := corr.2.2
    have ok : c.Uncolored i ∧ (i=q.finger ∨ i=q.finger+1) := by
      simpa only [outcome] using out
    have place : i=b.left.size ∨ i=b.left.size+1 := by
      have le : b.left.size=q.finger := info.2.1.trans finger.symm
      rw [le]
      exact ok.2
    have mem : b.items=xs := info.1.trans s.contents
    change 2*(q.transfers+1)+(q.transfers+(s.stop-q.finger)+1)+replyPotential (finish b mem i ok.1.real place) ≤ blockPotential s.blocks+6
    have bound := finish_potential b mem i ok.1.real place
    unfold blockPotential
    omega
  · change 2*(q.transfers+1)+q.transfers+blockPotential b ≤ blockPotential s.blocks+6
    unfold blockPotential
    omega

theorem Suspensions.retained_credit {first s : Closed xs} {calls cost}
    (h : Suspensions first s calls cost) :
    cost + blockPotential s.blocks ≤ blockPotential first.blocks + 6*calls := by
  induction h with
  | empty => simp
  | step hist hm he ih =>
    have local_ := split_potential _ _ hm
    dsimp only at local_
    rw [he] at local_
    simp only [replyPotential] at local_
    omega

theorem joined_credit (l r : Ends α) (f : List α)
    {s : Closed (l.tree.items++f++r.tree.items)} {calls cost}
    (h : Suspensions (join l r f) s calls cost)
    (c : ProtectedColoring (l.tree.items++f++r.tree.items).length) (hm : s.colors.Shrinks c) :
    let run := (s.split c hm).val
    cost + run.inspections + run.transfers + replyPotential run.reply ≤
      SplitArray.potential l.size + SplitArray.potential r.size + 6*f.length + 6*(calls+1) := by
  have prior := h.retained_credit
  change cost + blockPotential s.blocks ≤ SplitArray.potential l.size + SplitArray.potential r.size + 6*f.length + 6*calls at prior
  have now_ := split_potential s c hm
  dsimp only at *
  omega

end DCH.SplitterJoin

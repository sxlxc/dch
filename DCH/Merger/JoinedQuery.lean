module

public import DCH.Merger.JoinedCredit
import Mathlib.Tactic

/-! Record the measured protected join-split call in the geometric
refinement derivation, and attribute the potential to precisely the two
child handles or suspended state returned by the public splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open TreeSplitter
variable {S T : Finset Point} {G : Finset Shortcut}
local notation "Cert" => PointCertificate S T G

def joinedAnswerCredit {xs : List ℝ} : Answer ℝ xs → ℕ
  | .pause (.joined later) => SplitterJoin.blockPotential later.blocks
  | .pause (.empty _) => 0
  | .pause (.tree b _ _) => SplitArray.potential b.size
  | .split l _ r => SplitArray.potential l.ends.size+SplitArray.potential r.ends.size

theorem joined_public_credit {xs : List ℝ} (s : SplitterJoin.Closed xs) (ord : xs.Pairwise (· < ·))
    (c : ProtectedColoring xs.length) (hm : s.colors.Shrinks c) :
    joinedAnswerCredit ((Closed.joined s).query ord c hm).val=SplitterJoin.replyPotential (s.split c hm).val.reply := by
  have h (r : SplitterJoin.Reply xs) (prop : r.Correct c) :
      joinedAnswerCredit (joinedAnswer ord c r prop).val=SplitterJoin.replyPotential r := by
    cases r <;> rfl
  exact h _ _

/-- The geometrically queried response is the actual result of the first
call on the newly joined handle. If the site is split, the two open child
blocks include the pivot and carry the public splitter's two potentials. -/
theorem Refines.joined_payment {read : ℝ → SiteInput S} {p q : Cert} {L R : Open ℝ} {fresh : List ℝ} {added calls}
    (trace : Refines read p q (L.items++fresh++R.items) (TreeSplitter.join L R fresh) added calls) :
    ∃ (c : ProtectedColoring (L.items++fresh++R.items).length) (ord : (L.items++fresh++R.items).Pairwise (· < ·))
      (hm : (TreeSplitter.join L R fresh).colors.Shrinks c),
      SiteBits read p q (L.items++fresh++R.items) c ∧
      let publicCall := ((TreeSplitter.join L R fresh).query ord c hm).val
      let measured := ((SplitterJoin.join L.ends R.ends fresh).split c hm).val
      measured.inspections+measured.transfers+joinedAnswerCredit publicCall ≤
        SplitArray.potential L.ends.size+SplitArray.potential R.ends.size+6*fresh.length+6 ∧
      match publicCall with
      | .pause _ => added=[] ∧ calls=1
      | .split a x b => ∃ (v : Cert) (first rest : List Cert) (i j : ℕ), v.origin=(read x).p ∧
        Refines read p v a.items (TreeSplitter.close a) first i ∧ Refines read v q b.items (TreeSplitter.close b) rest j ∧
        added=first++v::rest ∧ calls=i+j+1 := by
  have one (c : ProtectedColoring (L.items++fresh++R.items).length) (ord : (L.items++fresh++R.items).Pairwise (· < ·))
      (hm : (TreeSplitter.join L R fresh).colors.Shrinks c) :
      let m := ((SplitterJoin.join L.ends R.ends fresh).split c hm).val
      m.inspections+m.transfers+joinedAnswerCredit ((TreeSplitter.join L R fresh).query ord c hm).val ≤
        SplitArray.potential L.ends.size+SplitArray.potential R.ends.size+6*fresh.length+6 := by
    let s := SplitterJoin.join L.ends R.ends fresh
    have cost := SplitterJoin.split_potential s c hm
    have same := joined_public_credit s ord c hm
    dsimp only at cost ⊢
    change _ + joinedAnswerCredit ((Closed.joined s).query ord c hm).val ≤ _
    exact (Nat.add_le_add_left same.le _).trans cost
  cases trace with
  | suspend c bits ord hm called gap =>
    refine ⟨c,ord,hm,bits,one c ord hm,?_⟩
    rw [called]; exact ⟨rfl,rfl⟩
  | select c bits ord hm v called origin key left right front back =>
    refine ⟨c,ord,hm,bits,one c ord hm,?_⟩
    rw [called]; exact ⟨v,_,_,_,_,origin,front,back,rfl,rfl⟩

end DCH.Merger

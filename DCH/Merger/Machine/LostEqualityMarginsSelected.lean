module

public import DCH.Merger.Machine.LostEqualityNext
public import DCH.Merger.ReestablishEnlarge

/-! The same saved words that select the working guards say exactly
whether the adjacent reverse band must be included on that side. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code BridgeCode Historical Set GuardIndex

variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
def widened {p q : End} : Margin p q→Bool | .same _=>false | .inverted ..=>true

theorem selected_margins {a b p q : End} {all_ : Sites table a b} (part : all_.Local p q) (loc : End→ℕ)
    {l r x : ℝ} (lb : a.point.1≤l) (rb : r≤b.point.1)
    (lp : Choice false all_.certs all_.equalities l x p) (rq : Choice true all_.certs all_.equalities r x q)
    {left right : Word} (ls : WorkingGuard.Slot false all_ loc l left) (rs : WorkingGuard.Slot true all_ loc r right) :
    ∃w : Expanded part,w.low.toRight.1≤l ∧ r≤w.high.toLeft.1 ∧ (widened w.left=true ↔ left≠.nil) ∧
      (widened w.right=true ↔ right≠.nil) := by
  have L : ∃ (u : End) (before : Sites table a u) (margin : Margin u p),u.toRight.1≤l ∧
      part.before=before.append (margin.sites table) ∧ (widened margin=true ↔ left≠.nil) := by
    cases lp with
    | outside near pos => exact ⟨_,part.before,.same _,near.2.1,part.before.append_done.symm,by simp [widened,ls.1 pos]⟩
    | inside e member col near neg =>
      obtain ⟨u,head,margin,bound,shape⟩ := part.left_margin lb (.inside e member col near neg)
      have hit := ls.2 e neg near
      cases margin with
      | same => exact (col.1.not_ge bound).elim
      | inverted f e width sign => exact ⟨_,head,.inverted f e width sign,bound,shape,by simp [widened,hit]⟩
  have R : ∃ (u : End) (after_ : Sites table u b) (margin : Margin q u),r≤u.toLeft.1 ∧
      part.after=(margin.sites table).append after_ ∧ (widened margin=true ↔ right≠.nil) := by
    cases rq with
    | outside near pos => exact ⟨_,part.after,.same _,neg_le_neg_iff.mp near.2.1,rfl,by simp [widened,rs.1 pos]⟩
    | inside e member col near neg =>
      obtain ⟨u,back,margin,bound,shape⟩ := part.right_margin rb (.inside e member col near neg)
      have hit := rs.2 e neg near
      cases margin with
      | same => exact ((neg_lt_neg_iff.mp col.1).not_ge bound).elim
      | inverted e f width sign => exact ⟨_,back,.inverted e f width sign,bound,shape,by simp [widened,hit]⟩
  obtain ⟨u,pre,m,lo,old,h⟩ := L
  obtain ⟨v,post,n,hi,new_,k⟩ := R
  exact ⟨⟨u,v,pre,post,m,n,old,new_⟩,lo,hi,h,k⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex

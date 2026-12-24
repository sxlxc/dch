module

public import DCH.Merger.ReestablishAnchorCell
public import DCH.Merger.ReestablishReverseHeld
import Mathlib.Tactic

/-! Cut a retained reverse wing at its outermost affected cell. The
remaining archive is stable, including its selected origins and every
suspended search. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable V}
local notation "End" => SiteEnd V S K

def endOrigins (p : SiteEnd T S K) := (p.names.map PointCertificate.origin).toFinset

theorem HeldSites.step_origins {p q r : End} (c : HeldCell tab p q) (t : HeldSites tab q r) :
    (step c t).origins=endOrigins p∪endOrigins q∪t.origins := by simp [endOrigins,origins]

theorem HeldSites.last_end {p q : End} (s : HeldSites tab p q) : q∈s.ends := by
  induction s with | done => simp [ends] | step c s ih => exact Finset.mem_insert_of_mem ih

theorem HeldSites.terminal_origins {p q : End} (s : HeldSites tab p q) (w : p.point.1<q.point.1) :
    endOrigins p⊆s.origins ∧ endOrigins q⊆s.origins := by
  induction s with
  | done p => exact w.false.elim
  | @step p q r cell tail ih =>
    rw [step_origins]
    refine ⟨fun a m => Finset.mem_union_left _ (Finset.mem_union_left _ m),?_⟩
    rcases eq_or_lt_of_le tail.order with eq|lt
    · obtain rfl := SiteEnd.column_injective eq
      exact fun a m => Finset.mem_union_left _ (Finset.mem_union_right _ m)
    · exact fun a m => Finset.mem_union_right _ ((ih lt).2 m)

theorem HeldSites.peel_last {p q : End} (s : HeldSites tab p q) (width : p.point.1<q.point.1) :
    ∃ (m : End) (head : HeldSites tab p m) (last : HeldCell tab m q), s=head.append (.step last (.done _)) ∧ m∈s.ends ∧ head.ends⊆s.ends ∧
      s.energy=head.energy+last.energy ∧ s.origins=head.origins∪endOrigins m∪endOrigins q := by
  induction s with
  | done => exact width.false.elim
  | @step p q r c t ih =>
    cases t with
    | done =>
      refine ⟨p,.done p,c,rfl,by simp [ends],by simp [ends],by simp [energy],?_⟩
      simp [origins,endOrigins]
    | step child rest =>
      have wide := child.order.1.trans_le rest.order
      obtain ⟨m,head,last,eq,mem,sub,cost,marks⟩ := ih wide
      refine ⟨m,.step c head,last,congrArg (fun x => HeldSites.step c x) eq,Finset.mem_insert_of_mem mem,?_,?_,?_⟩
      · intro a h
        rcases Finset.mem_insert.mp h with same|h
        · exact Finset.mem_insert.mpr (.inl same)
        · exact Finset.mem_insert_of_mem (sub h)
      · simp only [energy] at cost ⊢; omega
      · rw [step_origins,step_origins c head,marks]; simp only [Finset.union_assoc]

theorem HeldSites.peel_first {p q : End} (s : HeldSites tab p q) (width : p.point.1<q.point.1) :
    ∃ (m : End) (first : HeldCell tab p m) (tail : HeldSites tab m q), s=.step first tail ∧ m∈s.ends ∧ tail.ends⊆s.ends ∧
      s.energy=first.energy+tail.energy ∧ s.origins=endOrigins p∪endOrigins m∪tail.origins := by
  cases s with
  | done => exact width.false.elim
  | step c t => exact ⟨_,c,t,rfl,Finset.mem_insert_of_mem t.first_end,fun _ h => Finset.mem_insert_of_mem h,rfl,step_origins c t⟩

namespace Historical
variable {v : SpliceView} {l r : Point} {d : Bool}

theorem SameSourceEnd.origins {p : End} {p' : SiteEnd T S K} (rel : SameSourceEnd p p') : endOrigins p=endOrigins p' := by
  cases rel with
  | equality => rfl
  | selected c c' eq => simp [endOrigins,SiteEnd.names,eq]

namespace ReverseWing
variable (w : ReverseWing v V T l r d)
include w

theorem same_end (p : End) (h : Before (d:=d) (l:=l) (r:=r) p.point.1) : SameSourceEnd p (w.endpoint p h) := by
  cases p with | selected c => exact .selected _ _ rfl | equality e => exact .equality _ _ rfl

theorem sites_marks {p q : End} (hp : Before (l:=l) (r:=r) (d:=d) p.point.1) (hq : Before (l:=l) (r:=r) (d:=d) q.point.1) (s : HeldSites tab p q) (rows : CandidateTable T) :
    ∃ next : HeldSites rows (w.endpoint p hp) (w.endpoint q hq), tokens next=tokens s ∧ next.energy=s.energy ∧ next.origins=s.origins := by
  induction s with
  | done => exact ⟨.done _,rfl,rfl,rfl⟩
  | @step p q r c tail ih =>
    have mid := w.within hp hq ⟨c.order.1.le,tail.order⟩
    obtain ⟨head,same,bank⟩ := w.held hp mid c rows
    obtain ⟨rest,tailEq,credit,marks⟩ := ih mid hq
    refine ⟨.step head rest,?_,congrArg₂ Nat.add bank credit,?_⟩
    · simp only [tokens,tailEq,same,w.point,w.signal_end]
    rw [HeldSites.step_origins,HeldSites.step_origins,marks,(w.same_end p hp).origins,(w.same_end q mid).origins]

end ReverseWing
end Historical
end DCH.Merger

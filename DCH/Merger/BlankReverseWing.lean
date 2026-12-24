module

public import DCH.Merger.BlankEquality
public import DCH.Merger.ReestablishWingPieces
import Mathlib.Tactic

/-! The two ends of an inverted interval are on the same untouched wing. Its suspended searches keep the same tokens, origins and marked exits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace.Blank
variable {l r : Point} {v : SpliceView} {x : ℝ} {V : Finset Point} {old : List CutGuard}
  {p q z : SiteEnd S V H} {tab : CandidateTable S}
variable (edit : Blank v V T H old l r)
local notation "Prior" => SiteEnd S V H
local notation "Next" => SiteEnd S T H

variable {K : Finset Shortcut} {other : CandidateTable V} {next_ : CandidateTable T} {d : Bool}
variable {i j : SiteEnd V S K}
local notation "Off" => ReverseWing.Before (l:=l) (r:=r) (d:=d)

include edit in
theorem wing (cuts : ∀k∈H,k.Local (upperClosure S) (upperClosure V))
    (e f : EdgeEquality S V H)
    (neg : ∀x∈Ioo e.point.1 f.point.1,roof (UpperChain (discretize V H)) x<roof (UpperChain S) x) :
    f.point.1<l.1 ∨ r.1<e.point.1 := by
  by_contra! h
  have low : e.point.1<l.1 := lt_of_not_ge fun le => edit.no_equal cuts e ⟨le,h.2⟩
  have high : r.1<f.point.1 := lt_of_not_ge fun le => edit.no_equal cuts f ⟨h.1,le⟩
  have pos : l.1∈Ioo e.point.1 f.point.1 := ⟨low,(edit.bounds.1.trans edit.bounds.2).trans high⟩
  obtain ⟨g,m,lo,hi⟩ := edit.owner
  have here : l.1∈g.cut.extent (upperClosure V) := by
    rw [edit.index.geometry _ m]
    exact ⟨lo.le,((edit.bounds.1.trans edit.bounds.2).trans hi).le⟩
  exact (neg _ pos).not_ge (extent_zone (inner_between e.inner f.inner pos)
    (cuts _ ((edit.index.members _).mpr ⟨g,m,rfl⟩)) cuts here)

variable (w : ReverseWing v V T l r d)

theorem markers_off (p : SiteEnd V S K) (hp : Off p.point.1) :
    (w.endpoint p hp).marks=p.marks := by
  cases p with
  | equality => rfl
  | selected c =>
    change Off c.origin.1 at hp
    change {(w.selected c hp).left,(w.selected c hp).right}=({c.left,c.right} : Finset Point)
    rw [w.left_exit,w.right_exit]

theorem on_wing (a : Off i.point.1) (b : Off j.point.1) (s : HeldSites other i j)
    (newTab : CandidateTable T) :
    ∃next : HeldSites newTab (w.endpoint i a) (w.endpoint j b),
      ReverseWing.tokens next=ReverseWing.tokens s ∧ next.energy=s.energy ∧
      next.origins=s.origins ∧ endMarks next.ends=endMarks s.ends := by
  induction s with
  | done p =>
    refine ⟨.done _,rfl,rfl,rfl,?_⟩
    simp only [HeldSites.ends,endMarks,Finset.singleton_biUnion,markers_off]
  | @step p q z c tail ih =>
    have mid := w.within a b ⟨c.order.1.le,tail.order⟩
    obtain ⟨head,same,charge⟩ := w.held a mid c newTab
    obtain ⟨rest,kept,budget,ids,labels⟩ := ih mid b
    refine ⟨.step head rest,?_,congrArg₂ Nat.add charge budget,?_,?_⟩
    · simp only [ReverseWing.tokens,kept,same,w.point,w.signal_end]
    · rw [HeldSites.step_origins,HeldSites.step_origins,ids,(w.same_end p a).origins,
        (w.same_end q mid).origins]
    · simp only [HeldSites.ends,endMarks,Finset.biUnion_insert,markers_off]
      exact congrArg (p.marks∪·) labels

end SourceFace.Blank

end DCH.Merger

module

public import DCH.Merger.BlankReverseWing
public import DCH.Merger.CreateRetainReverse
import Mathlib.Tactic

/-! Rebase the reverse archive on the new candidate table. The same searches remain suspended on exactly the same blocks. -/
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

open Historical.Preserves
variable {s : Sites tab p q}

structure SameBack (edit : Blank v V T H old l r) (prior : Opposite (K:=K) other s.bands)
    (now : Opposite (K:=K) next_ (edit.sites s).bands) : Prop where
  searches : now.blocks.map heldCode=prior.blocks.map heldCode
  energy : now.energy=prior.energy
  origins : now.selections.image PointCertificate.origin=prior.selections.image PointCertificate.origin
  marked : endMarks now.ends=endMarks prior.ends

include edit in
theorem where_kept (cuts : ∀k∈H,k.Local (upperClosure S) (upperClosure V))
    (e f : EdgeEquality S V H) (less : e.point.1<f.point.1)
    (neg : ∀x∈Ioo e.point.1 f.point.1,roof (UpperChain (discretize V H)) x<roof (UpperChain S) x)
    (a b : EdgeEquality V S K) (ha : a.point=e.point) (hb : b.point=f.point) :
    ∃d,ReverseWing.Before (l:=l) (r:=r) (d:=d) a.point.1 ∧
      ReverseWing.Before (l:=l) (r:=r) (d:=d) b.point.1 := by
  rw [ha,hb]
  rcases edit.wing cuts e f neg with low|high
  · exact ⟨false,less.trans low,low⟩
  · exact ⟨true,high,high.trans less⟩

theorem opposite (cuts : ∀k∈H,k.Local (upperClosure S) (upperClosure V))
    (s : Sites tab p q) (prior : Opposite (K:=K) other s.bands) (newTab : CandidateTable T) :
    ∃now : Opposite (K:=K) newTab (edit.sites s).bands,SameBack edit prior now := by
  induction s with
  | done p =>
    cases prior
    exact ⟨.done,rfl,rfl,rfl,by simp [Opposite.ends,endMarks]⟩
  | @step p q z c tail ih =>
    cases c with
    | forward p q ar sound width =>
      cases prior with
      | forward _ _ prev =>
        obtain ⟨rest,ok⟩ := ih prev
        exact ⟨.forward _ _ rest,ok.searches,ok.energy,ok.origins,ok.marked⟩
    | reverse e f width neg =>
      cases prior with
      | reverse _ _ a b lo hi cells prev =>
        obtain ⟨rest,ok⟩ := ih prev
        obtain ⟨d,one,two⟩ := edit.where_kept cuts e f width neg a b lo hi
        let w : ReverseWing v V T l r d := ⟨edit.valid,edit.left,edit.right⟩
        obtain ⟨next,code,cost,names,marks⟩ := on_wing (i:=.equality a) (j:=.equality b) w one two cells newTab
        change HeldSites newTab (.equality (w.crossing a one)) (.equality (w.crossing b two)) at next
        have ha : (w.crossing a one).point=(edit.equality e).point := lo
        have hb : (w.crossing b two).point=(edit.equality f).point := hi
        let cur := Opposite.reverse (edit.equality e) (edit.equality f) (w.crossing a one)
          (w.crossing b two) ha hb next rest
        refine ⟨cur,?_,?_,?_,?_⟩
        · change cur.blocks.map heldCode=(Opposite.reverse e f a b lo hi cells prev).blocks.map heldCode
          unfold cur
          rw [Opposite.blocks,Opposite.blocks,
            List.map_cons,List.map_cons,ok.searches]
          exact congrArg (fun t => (a.point,b.point,t) :: prev.blocks.map heldCode) code
        · exact congrArg₂ Nat.add cost ok.energy
        · change cur.selections.image PointCertificate.origin=
            (Opposite.reverse e f a b lo hi cells prev).selections.image PointCertificate.origin
          unfold cur
          rw [Opposite.reverse_origins,Opposite.reverse_origins]
          exact congrArg₂ (· ∪ ·) names ok.origins
        · change endMarks cur.ends=endMarks (Opposite.reverse e f a b lo hi cells prev).ends
          unfold cur
          rw [Opposite.ends,Opposite.ends,next.full_names,cells.full_names,endMarks_union,endMarks_union]
          exact congrArg₂ (· ∪ ·) marks ok.marked

end SourceFace.Blank

end DCH.Merger

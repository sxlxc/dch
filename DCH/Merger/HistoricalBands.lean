module

public import DCH.Merger.RestoredBands
public import DCH.Merger.InitialStored
import Mathlib.Tactic

/-! Read the former orientation from the preceding repair's fused bands.
Each old forward cell carries its archived splitter. A maximal former
reverse streak carries two genuine crossing handles and its strict roof
comparison. After an inward edit its open interior is still reversed. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S T U V : Finset Point} {H G : Finset Shortcut}
local notation "Old" => SiteEnd S V G
local notation "Prior" => discretize V G

namespace Updated

def reverseEnd {e : EdgeEquality S V G} : Updated T U H (.equality e) → ReverseEnd S T H
  | .equality _ z _ => .equality z
  | .lost e _ => .cut e.point.1

theorem reverse_column {e : EdgeEquality S V G} (u : Updated T U H (.equality e)) :
    u.reverseEnd.column=e.point.1 := by
  cases u with
  | equality _ z eq => exact congrArg Prod.fst eq
  | lost => rfl

theorem reverse_checked {e : EdgeEquality S V G} (u : Updated T U H (.equality e)) :
    u.reverseEnd.Checked U := by
  cases u with
  | equality => trivial
  | lost e lt => exact lt.trans_eq e.height

end Updated

namespace Historical

inductive Cell (table : CandidateTable S) : Old → Old → Type
  | forward (p q : Old) (a : Archived table p q)
      (sound : (Band.normal p q).Sound Prior) (width : p.point.1<q.point.1) : Cell table p q
  | reverse (e f : EdgeEquality S V G) (width : e.point.1<f.point.1)
      (old : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) x < roof (UpperChain S) x) :
      Cell table (.equality e) (.equality f)

variable {table : CandidateTable S}

def Cell.band {p q : Old} : Cell table p q → SiteBand S V G
  | .forward p q .. => .ordinary (.normal p q)
  | .reverse e f .. => .reversed (.equality e) (.equality f)

theorem Cell.width {p q : Old} (c : Cell table p q) : p.point.1<q.point.1 := by cases c <;> assumption

inductive Sites (table : CandidateTable S) : Old → Old → Type
  | done (p : Old) : Sites table p p
  | step {p q r : Old} (cell : Cell table p q) (tail : Sites table q r) : Sites table p r

def Sites.bands {p q : Old} : Sites table p q → List (SiteBand S V G)
  | .done _ => []
  | .step c s => c.band :: s.bands

def Sites.cuts {p q : Old} : Sites table p q → List ℝ
  | .done _ => []
  | .step (q:=b) _ s => b.point.1 :: s.cuts

theorem Sites.order {p q : Old} (s : Sites table p q) : p.point.1≤q.point.1 := by
  induction s with
  | done => rfl
  | step c _ ih => exact c.width.le.trans ih

theorem of_fused {l r : ℝ} {F : List (SiteBand S V G)} (fused : SiteBand.Fused Prior l r F)
    (available : Available table F) (guards : roof (UpperChain S) l≤roof (UpperChain Prior) l ∧
      roof (UpperChain S) r≤roof (UpperChain Prior) r) (p : Old) (starts : p.point.1=l) :
    ∃ (q : Old) (out : Sites table p q), out.bands=F ∧ q.point.1=r := by
  have one (c : SiteBand S V G) (mem : c∈F) :
      ∃ (p q : Old) (cell : Cell table p q), cell.band=c ∧ p.point.1=c.lo ∧ q.point.1=c.hi := by
    obtain ⟨sound,_,width,_⟩ := fused.tiling.restrictions c mem
    cases c with
    | ordinary b =>
      cases b with
      | normal p q => exact ⟨p,q,.forward p q (available p q mem).some sound width,rfl,rfl,rfl⟩
      | inverted e f => exact (fused.ordinary _ mem e f rfl).elim
    | reversed a b =>
      cases a with
      | cut x =>
        have atLeft : x=l := (fused.ends _ mem).1 rfl
        exact (sound.1.not_ge (atLeft ▸ guards.1)).elim
      | equality e =>
        cases b with
        | cut x =>
          have atRight : x=r := (fused.ends _ mem).2 rfl
          exact (sound.2.1.not_ge (atRight ▸ guards.2)).elim
        | equality f => exact ⟨_,_,.reverse e f width sound.2.2,rfl,rfl,rfl⟩
  have tile := fused.tiling
  clear available fused guards
  induction tile generalizing p with
  | nil => exact ⟨p,.done p,rfl,starts⟩
  | cons c sound width tail ih =>
    obtain ⟨u,v,cell,band,first,last⟩ := one c List.mem_cons_self
    obtain rfl := SiteEnd.column_injective (starts.trans first.symm)
    obtain ⟨q,ss,eq,ends⟩ := ih v last (fun z hz => one z (List.mem_cons_of_mem _ hz))
    exact ⟨q,.step cell ss,by simp only [Sites.bands,band,eq],ends⟩

theorem reverse_stays (e f : EdgeEquality S V G) (width : e.point.1<f.point.1)
    (prior : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) x < roof (UpperChain S) x)
    (a : Updated T U H (.equality e)) (b : Updated T U H (.equality f))
    (model : RoofSite S T U H e.point.1 f.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G) :
    SiteBand.Tiling U e.point.1 f.point.1 [.reversed a.reverseEnd b.reverseEnd] := by
  have low (x : ℝ) (h : x∈Ioo e.point.1 f.point.1) : roof (UpperChain U) x < roof (UpperChain S) x := by
    have newroof : (x,roof (UpperChain U) x)∈upperClosure U := closure_iff_roof.mpr ⟨model.span ⟨h.1.le,h.2.le⟩,le_rfl⟩
    rw [model.clipped] at newroof
    have oldroof := shrink newroof
    rw [←discretize_exact] at oldroof
    exact (closure_iff_roof.mp oldroof).2.trans_lt (prior x h)
  let c : SiteBand S T H := .reversed a.reverseEnd b.reverseEnd
  have left : c.lo=e.point.1 := a.reverse_column
  have right : c.hi=f.point.1 := b.reverse_column
  have sound : c.Sound U := ⟨a.reverse_checked,b.reverse_checked,by simpa only [a.reverse_column,b.reverse_column] using low⟩
  rw [←left,←right]
  exact .cons c sound (left ▸ right ▸ width) (.nil _)

end Historical
end DCH.Merger

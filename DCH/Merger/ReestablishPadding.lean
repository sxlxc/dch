module

public import DCH.Merger.ReestablishEnlarge
import Mathlib.Tactic

/-! Attach the retained parts of old negative streaks to the computed
inner bands. A vanished inner equality becomes a cut in the corresponding
margin. Fusion then removes that cut before the archive is published. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "B" => SiteBand S T G

inductive Terminal (W : EdgeWindows S U) : {p q : Old} → {s : Sites table p q} → {a : Updated T U G p} →
    {arr : ColumnArray (UpperChain U)} → {F : List B} → Pass W s a arr F → Updated T U G q → Prop
  | done (p : Old) (a : Updated T U G p) (arr : ColumnArray (UpperChain U)) : Terminal W (.done p a arr) a
  | step {c : Cell table p q} {tail : Sites table q r} {arr a b} {Front Back : List B}
      {scan : b.current.inversions=(if (arr.align q.point.1).2.2.1.2<q.point.2 then 1 else 0)}
      {one : Step W c a b Front} {rest : Pass W tail b (arr.align q.point.1).2.1 Back} {last}
      (stop_ : Terminal W rest last) : Terminal W (.step arr a b scan one rest) last

theorem Pass.terminal {W : EdgeWindows S U} {p q : Old} {s : Sites table p q} {a arr F} (run : Pass (T:=T) (H:=G) W s a arr F) :
    ∃ b, Terminal W run b := by
  induction run with
  | done => exact ⟨_,.done ..⟩
  | step _ _ _ scan one _ ih => obtain ⟨b,stop_⟩ := ih; exact ⟨b,.step (scan:=scan) (one:=one) stop_⟩

def Retagged {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V) (p : Old) (hp : StableEnd v p) : Updated T U G p := by
  cases p with
  | selected c => exact .selected c (.retains (by exact (match h : retype edit shrunk (.selected c) hp with
        | .selected c' => c' | .equality _ => by simp [retype] at h)) rfl)
  | equality e => exact .equality e (by exact (match h : retype edit shrunk (.equality e) hp with
        | .equality e' => e' | .selected _ => by simp [retype] at h)) rfl

def Margin.bands {p q : Old} : (m : Margin p q) → Updated T U G p → Updated T U G q → List B
  | .same _,_,_ => []
  | .inverted _ _ _ _,a,b => [.reversed a.reverseEnd b.reverseEnd]

theorem Margin.spec {p q : Old} (m : Margin p q) (a : Updated T U G p) (b : Updated T U G q)
    (model : RoofSite S T U G p.point.1 q.point.1) (shrunk : upperClosure T⊆upperClosure V) :
    SiteBand.Tiling U p.point.1 q.point.1 (m.bands a b) ∧ Available table (m.bands a b) ∧
    (m.bands a b).flatMap SiteBand.pair=[] ∧ siteOrigins (m.bands a b)=∅ := by
  cases m with
  | same => exact ⟨.nil _,(fun _ _ h => by cases h),rfl,rfl⟩
  | inverted e f width sign => exact ⟨reverse_stays e f width sign a b model (clippedRegion_mono shrunk G),
      (fun _ _ h => by simp [bands] at h),rfl,rfl⟩

end DCH.Merger.Historical

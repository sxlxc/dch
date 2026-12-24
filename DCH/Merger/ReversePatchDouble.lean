module

public import DCH.Merger.ReversePatchWings
import Mathlib.Tactic

/-! A join retains the exteriors of both old blocks. It consumes the two searches at each shield and any intervening blocks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReversePatch
open ReverseJobs ReverseWing

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}



theorem joined_records (run : DoubleRead v read m k out time) (mid : List Prior) :
    Change (flat (m::(mid++[k]))) (flat out) time := by
  cases run with
  | @join a b c f i j u z start stop' before after head tail lo hi one two first last keepL keepR
      walkL walkR atLeft atRight inside left right lower upper front core back side₁ side₂ inner =>
    obtain ⟨pre,A,l₁,l₂,lc,ls,le⟩ := two_before one side₁ first
    obtain ⟨post,B,r₁,r₂,rc,rs,re⟩ := two_after two side₂ last
    have mid' : i.origin.1≤z.origin.1 := (congrArg Prod.fst first.symm).trans_le core.order
    have paid := fit (ReverseJobs.join inner ⟨(congrArg Prod.fst first).le,mid'⟩)
    refine ⟨⟨pre,[l₁,l₂]++(flat mid++[r₁,r₂]),A++(tokens core++B),post⟩,?_,?_,?_⟩
    · rw [flat_cons,flat_append,flat_single]
      change tokens before++(flat mid++tokens after)=_
      simp only [Cut.before,lc,rc,List.append_assoc]
    · rw [flat_single]
      change tokens (front.append (core.append back))=_
      simp only [Cut.after,tokens_append,ls,rs,List.append_assoc]
    · simp only [List.length_append]
      omega

theorem separate_records {front back : List Block} {a b : ℕ} {x y : Point}
    (left : OpenRead v read false m x front a) (right : OpenRead v read true k y back b)
    (mid : List Prior) (core : List Block) :
    Change (flat (m::(mid++[k]))) (flat (front++(core++back))) (a+(flat core).length+b) := by
  obtain ⟨pre,A,l₁,l₂,lc,ls,le⟩ := left_records left
  obtain ⟨post,B,r₁,r₂,rc,rs,re⟩ := right_records right
  refine ⟨⟨pre,[l₁,l₂]++(flat mid++[r₁,r₂]),A++(flat core++B),post⟩,?_,?_,?_⟩
  · rw [flat_cons,flat_append,flat_single]
    simp only [Cut.before,lc,rc,List.append_assoc]
  · simp only [Cut.after,flat_append,ls,rs,List.append_assoc]
  · simp only [List.length_append]
    omega

end ReversePatch
end DCH.Merger

module

public import DCH.Merger.ReverseJobOpen
import Mathlib.Tactic

/-! When both old openings become a single band the link between the shields is scanned once. Neither outer thread is traversed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReverseJobs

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

theorem open_both (run : DoubleRead v read m k out time) :
    ∃js t,Batch out js t time ∧ ∃j∈js,LeftLimit (T:=T) m j.lo ∧ RightLimit (T:=T) k j.hi := by
  cases run with
  | @join a b c f i j u z start stop' before after head tail lo hi one two first last keepL keepR
      walkL walkR atLeft atRight inside left right lower upper front core back side₁ side₂ inner =>
    obtain ⟨oldL,newL,pre,A,leftEq,leftKey,leftOrd,posL,firstCost⟩ := left_wing side₁ first keepL
    obtain ⟨oldR,newR,B,suff,rightEq,rightKey,rightOrd,posR,lastCost⟩ := right_wing side₂ last keepR
    have bound₁ := before_shield A leftKey leftOrd first
    have bound₂ := after_shield B rightKey rightOrd last
    have mid : i.origin.1≤z.origin.1 := (congrArg Prod.fst first.symm).trans_le core.order
    have high := mid.trans ((congrArg Prod.fst last).trans_le bound₂)
    have paid := join inner ⟨(congrArg Prod.fst first).le,mid⟩
    let e : Entry (⟨start,stop',front.append (core.append back)⟩ : Block) :=
      ⟨newL,newR,A.append (core.append B),
        ⟨pre,suff,by simp only [leftEq,rightEq,concat]⟩,_,left,bound₁,high⟩
    refine ⟨_,_,Batch.one e ?_,_,List.mem_cons_self,
      left_limit (m:=⟨a,b,before⟩) one leftOrd leftKey posL,
      right_limit (m:=⟨c,f,after⟩) two rightOrd rightKey posR⟩
    have := portion_append core B
    exact (portion_append A (core.append B)).trans (by omega)

end ReverseJobs

end DCH.Merger

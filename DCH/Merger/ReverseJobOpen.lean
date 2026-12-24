module

public import DCH.Merger.ReverseJobEnds
import Mathlib.Tactic

/-! The new band contains an unvisited part. Start at the shield cursor and collect only the adjusted cell and the extension to the closing equality. -/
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

theorem open_left (run : OpenRead v read false m hit out time) :
    ∃js t,Batch out js t time ∧ ∃j∈js,LeftLimit (T:=T) m j.lo ∧ j.hi=hit.1 := by
  cases run with
  | @left a b c f i h before head old piece same kept walk atSide inside cur loaded side core repair build =>
    obtain ⟨oldEnd,newEnd,front,result,eq,match_,ord,pos,cost⟩ := left_wing repair same kept
    have lower := before_shield result match_ ord same
    have upper := (congrArg Prod.fst same.symm).trans_le core.order
    have paid := extend build ⟨(congrArg Prod.fst same).le,upper⟩
    let e : Entry (⟨f,c,side.append core⟩ : Block) :=
      ⟨newEnd,.equality c,result.append core,
        ⟨front,.done _,by simp only [eq,stop,concat]⟩,_,cur,lower,upper⟩
    refine ⟨_,_,Batch.one e ?_,_,List.mem_cons_self,
      left_limit (m:=⟨a,b,before⟩) piece ord match_ pos,rfl⟩
    exact (portion_append result core).trans (by omega)

theorem open_right (run : OpenRead v read true m hit out time) :
    ∃js t,Batch out js t time ∧ ∃j∈js,RightLimit (T:=T) m j.hi ∧ j.lo=hit.1 := by
  cases run with
  | @right a b c f i h before tail old piece same kept walk atSide inside cur loaded side core repair build =>
    obtain ⟨oldEnd,newEnd,result,back,eq,match_,ord,pos,cost⟩ := right_wing repair same kept
    have lower := core.order.trans_eq (congrArg Prod.fst same)
    have upper := after_shield result match_ ord same
    have paid := extend build ⟨lower,(congrArg Prod.fst same).ge⟩
    let e : Entry (⟨c,f,core.append side⟩ : Block) :=
      ⟨.equality c,newEnd,core.append result,
        ⟨.done _,back,by simp only [eq,concat,HeldSites.append]⟩,_,cur,lower,upper⟩
    refine ⟨_,_,Batch.one e ?_,_,List.mem_cons_self,
      right_limit (m:=⟨a,b,before⟩) piece ord match_ pos,rfl⟩
    exact (portion_append core result).trans (by omega)

end ReverseJobs

end DCH.Merger

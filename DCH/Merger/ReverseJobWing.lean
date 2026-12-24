module

public import DCH.Merger.ReverseJobBatch
import Mathlib.Tactic

/-! Read just the one outward anchor cell of a wing. Equality of the linked searches suffices to identify the exterior endpoint of the payment interval. -/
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

theorem wing_points {a b : Old} {old : HeldSites source a b}
    (same : ReverseWing.tokens s=ReverseWing.tokens old) :
    (p.point=a.point → q.point=b.point) ∧ (q.point=b.point → p.point=a.point) := by
  induction s generalizing a with
  | done =>
    cases old with
    | done => exact ⟨id,id⟩
    | step => cases same
  | step c more ih =>
    cases old with
    | done => cases same
    | step d rest =>
      simp only [ReverseWing.tokens,List.cons.injEq,Prod.mk.injEq] at same
      exact ⟨fun _ => (ih same.2).1 same.1.2.1,fun _ => same.1.1⟩

theorem left_wing {head : HeldSites source (.equality left) (.selected i)}
    {side : HeldSites tab (.equality e) (.selected h)}
    {cur : Cursor D i.origin.1} (run : WingRead v cur false head side time)
    (same : h.origin=i.origin) (kept : e.point=left.point) :
    ∃(a : Old) (b : End) (front : HeldSites tab (.equality e) b) (result : HeldSites tab b (.selected h)),
      side=front.append result ∧ b.point=a.point ∧ a.Ordered (.selected i) ∧
      (∃ (t : HeldSites source (.equality left) a) (c : HeldCell source a (.selected i)),
        head=t.append (.step c (.done _))) ∧ portion result≤time := by
  cases run with
  | left prior c front result eq action =>
    have bill := anchor action ⟨result.order.trans_eq (congrArg Prod.fst same), (congrArg Prod.fst same).ge⟩
    exact ⟨_,_,front,result,rfl,(wing_points eq).1 kept,c.order,⟨_,_,rfl⟩,by omega⟩

theorem right_wing {tail : HeldSites source (.selected i) (.equality right)}
    {side : HeldSites tab (.selected h) (.equality e)}
    {cur : Cursor D i.origin.1} (run : WingRead v cur true tail side time)
    (same : h.origin=i.origin) (kept : e.point=right.point) :
    ∃(a : Old) (b : End) (result : HeldSites tab (.selected h) b) (back : HeldSites tab b (.equality e)),
      side=result.append back ∧ b.point=a.point ∧ (SiteEnd.selected i).Ordered a ∧
      (∃ (c : HeldCell source (.selected i) a) (t : HeldSites source a (.equality right)),
        tail=.step c t) ∧ portion result≤time := by
  cases run with
  | right c prior result back eq action =>
    have bill := anchor action ⟨(congrArg Prod.fst same).le,
      (congrArg Prod.fst same).symm.trans_le result.order⟩
    exact ⟨_,_,result,back,rfl,(wing_points eq).2 kept,c.order,⟨_,_,rfl⟩,by omega⟩

end ReverseJobs

end DCH.Merger

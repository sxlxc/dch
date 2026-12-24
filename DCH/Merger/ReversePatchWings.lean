module

public import DCH.Merger.ReversePatchRecords
import Mathlib.Tactic

/-! A shield gives direct access to the two old search handles adjacent to it. Nothing beyond them is read or copied. -/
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



theorem two_before {before : HeldSites source (.equality left) (.equality right)}
    {head : HeldSites source (.equality left) (.selected i)}
    {old : Archived source (.selected i) (.equality right)}
    {side : HeldSites tab (.equality e) (.selected h)}
    {cur : Cursor D i.origin.1} (piece : before.LastOpen head old)
    (run : WingRead v cur false head side time) (same : h.origin=i.origin) :
    ∃(pre new : Tape) (a b : Slot), tokens before=pre++[a,b] ∧ tokens side=pre++new ∧
      new.length≤time := by
  obtain ⟨arc,rfl,_⟩ := piece
  cases run with
  | left prior c front result eq action =>
    have bill := fit (anchor action ⟨result.order.trans_eq (congrArg Prod.fst same),
      (congrArg Prod.fst same).ge⟩)
    rw [tokens_append,tokens_append,tokens_append,eq,List.append_assoc]
    exact ⟨_,_,_,_,rfl,rfl,by omega⟩

theorem two_after {after : HeldSites source (.equality left) (.equality right)}
    {tail : HeldSites source (.selected i) (.equality right)}
    {old : Archived source (.equality left) (.selected i)}
    {side : HeldSites tab (.selected h) (.equality e)}
    {cur : Cursor D i.origin.1} (piece : after.FirstOpen tail old)
    (run : WingRead v cur true tail side time) (same : h.origin=i.origin) :
    ∃(post new : Tape) (a b : Slot), tokens after=[a,b]++post ∧ tokens side=new++post ∧
      new.length≤time := by
  obtain ⟨arc,rfl,_⟩ := piece
  cases run with
  | right c prior result back eq action =>
    have bill := fit (anchor action ⟨(congrArg Prod.fst same).le,
      (congrArg Prod.fst same).symm.trans_le result.order⟩)
    rw [tokens_append,eq]
    exact ⟨tokens prior,tokens result,_,_,rfl,rfl,by omega⟩

theorem left_records (run : OpenRead v read false m hit out time) :
    ∃(pre new : Tape) (a b : Slot), tokens m.cells=pre++[a,b] ∧ flat out=pre++new ∧
      new.length≤time := by
  cases run with
  | @left a b c f i h before head old piece same kept walk atSide inside cur loaded side core repair build =>
    obtain ⟨pre,new,u,z,was,sideEq,cost⟩ := two_before piece repair same
    have upper := (congrArg Prod.fst same.symm).trans_le core.order
    have paid := fit (extend build ⟨(congrArg Prod.fst same).le,upper⟩)
    refine ⟨pre,new++tokens core,u,z,was,?_,by rw [List.length_append]; omega⟩
    rw [flat_single]
    change tokens (side.append core)=_
    rw [tokens_append,sideEq,List.append_assoc]

theorem right_records (run : OpenRead v read true m hit out time) :
    ∃(post new : Tape) (a b : Slot), tokens m.cells=[a,b]++post ∧ flat out=new++post ∧
      new.length≤time := by
  cases run with
  | @right a b c f i h before tail old piece same kept walk atSide inside cur loaded side core repair build =>
    obtain ⟨post,new,u,z,was,sideEq,cost⟩ := two_after piece repair same
    have lower := core.order.trans_eq (congrArg Prod.fst same)
    have paid := fit (extend build ⟨lower,(congrArg Prod.fst same).ge⟩)
    refine ⟨post,tokens core++new,u,z,was,?_,by rw [List.length_append]; omega⟩
    rw [flat_single]
    change tokens (core.append side)=_
    rw [tokens_append,sideEq,List.append_assoc]

end ReversePatch
end DCH.Merger

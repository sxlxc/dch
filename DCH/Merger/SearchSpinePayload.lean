module

public import DCH.Merger.SearchSpineOutput
import Mathlib.Tactic

/-! A packet emitted by a boundary read contains only the two inner repairs, excluding all retained records. The same read pays for its size. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseJobs ReverseWing

variable {S T V : Finset Point} {H K : Finset Shortcut} {source : CandidateTable V}
  {tab : CandidateTable T} {v : SpliceView} {low high : Point} {read : GuardAccess}
  {was mid : List (HeldSegment S K source)} {m k : HeldSegment S K source}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {time : ℕ}
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "N" => PointCertificate T S K
local notation "X" => EdgeEquality S T H
local notation "Bnd" => SiteBand S T H
variable {j : ℝ} {p q : SiteEnd V S K} {e f : SiteEnd T S K}
  {finger : Cursor (UpperChain (discretize S K)) j} {dir : Bool}
  {old : HeldSites source p q} {side : HeldSites tab e f}

variable {left right : EdgeEquality V S K} {i : PointCertificate V S K} {h : PointCertificate T S K}
  {e' : EdgeEquality T S K} {hit : Point} {new : Tape}

theorem two_before {before : HeldSites source (.equality left) (.equality right)}
    {head : HeldSites source (.equality left) (.selected i)}
    {old : Archived source (.selected i) (.equality right)}
    {side : HeldSites tab (.equality e') (.selected h)}
    {cur : Cursor D i.origin.1} (piece : before.LastOpen head old)
    (run : WingOutput v cur false head side time new) (same : h.origin=i.origin) :
    ∃(pre : Tape) (a b : Slot), tokens before=pre++[a,b] ∧ tokens side=pre++new ∧
      new.length≤time := by
  obtain ⟨arc,rfl,_⟩ := piece
  cases run with
  | left prior c front result eq action =>
    have bill := fit (anchor action ⟨result.order.trans_eq (congrArg Prod.fst same),
      (congrArg Prod.fst same).ge⟩)
    rw [tokens_append,tokens_append,tokens_append,eq,List.append_assoc]
    exact ⟨_,_,_,rfl,rfl,by omega⟩

theorem two_after {after : HeldSites source (.equality left) (.equality right)}
    {tail : HeldSites source (.selected i) (.equality right)}
    {old : Archived source (.equality left) (.selected i)}
    {side : HeldSites tab (.selected h) (.equality e')}
    {cur : Cursor D i.origin.1} (piece : after.FirstOpen tail old)
    (run : WingOutput v cur true tail side time new) (same : h.origin=i.origin) :
    ∃(post : Tape) (a b : Slot), tokens after=[a,b]++post ∧ tokens side=new++post ∧
      new.length≤time := by
  obtain ⟨arc,rfl,_⟩ := piece
  cases run with
  | right c prior result back eq action =>
    have bill := fit (anchor action ⟨(congrArg Prod.fst same).le,
      (congrArg Prod.fst same).symm.trans_le result.order⟩)
    rw [tokens_append,eq]
    exact ⟨tokens prior,_,_,rfl,rfl,by omega⟩

theorem left_records (run : SideOutput v read false m hit out time new) :
    ∃(pre : Tape) (a b : Slot), tokens m.cells=pre++[a,b] ∧ flat out=pre++new ∧
      new.length≤time := by
  cases run with
  | @left a b c f i h before head old piece same kept walk atSide inside emitted cur loaded side core repair build =>
    obtain ⟨pre,u,z,was,sideEq,cost⟩ := two_before piece repair same
    have upper := (congrArg Prod.fst same.symm).trans_le core.order
    have paid := fit (extend build ⟨(congrArg Prod.fst same).le,upper⟩)
    refine ⟨pre,u,z,was,?_,by rw [List.length_append]; omega⟩
    rw [flat_single]
    change tokens (side.append core)=_
    rw [tokens_append,sideEq,List.append_assoc]

theorem right_records (run : SideOutput v read true m hit out time new) :
    ∃(post : Tape) (a b : Slot), tokens m.cells=[a,b]++post ∧ flat out=new++post ∧
      new.length≤time := by
  cases run with
  | @right a b c f i h before tail old piece same kept walk atSide inside emitted cur loaded side core repair build =>
    obtain ⟨post,u,z,was,sideEq,cost⟩ := two_after piece repair same
    have lower := core.order.trans_eq (congrArg Prod.fst same)
    have paid := fit (extend build ⟨lower,(congrArg Prod.fst same).ge⟩)
    refine ⟨post,u,z,was,?_,by rw [List.length_append]; omega⟩
    rw [flat_single]
    change tokens (core.append side)=_
    rw [tokens_append,sideEq,List.append_assoc]


end Spine
end DCH.Merger.ReversePatch

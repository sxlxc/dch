module

public import DCH.Merger.SearchSpineOutput
import Mathlib.Tactic

/-! Erasing the emitted packets recovers the ordinary boundary action, including its exact work and its input guards. -/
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

open Physical.PaperReplace.EqualityIndex

theorem WingOutput.erase (run : WingOutput v finger dir old side time xs) :
    WingRead v finger dir old side time := by
  cases run with
  | left h c a r eq action => exact .left h c a r eq action
  | right c h r a eq action => exact .right c h r a eq action

theorem SideOutput.erase (run : SideOutput v read dir m low out time xs) :
    OpenRead v read dir m low out time := by
  cases run with
  | left before head old piece same kept loaded side core repair build =>
    exact .left before head old piece same kept loaded side core repair.erase build
  | right before tail old piece same kept loaded side core repair build =>
    exact .right before tail old piece same kept loaded side core repair.erase build

theorem JointOutput.erase (run : JointOutput v read m k out time xs) :
    DoubleRead v read m k out time := by
  cases run with
  | join before after head tail lo hi one two first last keepL keepR
      lower upper front core back a b inner =>
    exact .join before after head tail lo hi one two first last keepL keepR
      lower upper front core back a.erase b.erase inner

theorem Output.erase {tip₁ tip₂ : Option Point}
    (run : Output v read low high was tip₁ tip₂ core out time xs) :
    BoundaryAction v read low high was tip₁ tip₂ core out time := by
  cases run with
  | closed core a b => exact .closed core a b
  | left core a b mem key action => exact .left core a b mem key action.erase
  | right core a b mem key action => exact .right core a b mem key action.erase
  | both core a b ml mr kl kr l r => exact .both core a b ml mr kl kr l.erase r.erase
  | joined a b ml mr kl kr action => exact .joined a b ml mr kl kr action.erase

end Spine
end DCH.Merger.ReversePatch

module

public import DCH.Merger.SearchSpineSeeds
public import DCH.Merger.Machine.LostEqualitySeekPoint
import Mathlib.Tactic

/-! Search the old intersection markers directly on the interleaved
list. Check both working guards, even if one is an inward equality.
Use the stored crossing signal to avoid reading a public pointer at a
selected vertex. A null header address is a genuine last guard. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine CertificateEventDelta
abbrev Markers := Ref → ℕ

variable {ids : Markers} {pub : Point → EndRow} {pt : Point} {den : ℝ}

/-- One field on each crossing record points to its public handle. -/
def Labelled (ss : Sites table u w) (ids : Markers) (pub : Point → EndRow) :=
  ∀q∈crossingPoints ss, ids (atGuard w.point q)=(pub q).addr

/-- Six units for the signal read and eight more for branching, one
product, the column test, the public field, the stop test and the next link. -/
def findMarker (g : Store) (ids : Markers) (num den : ℝ) (stop : Ref) :
    ℕ → Ref → TimeM ℕ (Option (Option ℕ))
  | 0,_ => do
    TimeM.tick 1
    pure none
  | fuel+1,ptr => do
    let tag ← probe g ptr
    TimeM.tick 8
    let some s := tag | return none
    if s.crossing ∧ num=s.left*den then return some (some (ids ptr))
    if ptr=stop then return some none
    findMarker g ids num den stop fuel (g.next ptr)

theorem findMarker_time (g : Store) (ids : Markers) (num den : ℝ) (stop ptr : Ref) (fuel : ℕ) :
    (findMarker g ids num den stop fuel ptr).time≤14*fuel+1 := by
  induction fuel generalizing ptr with
  | zero => exact le_rfl
  | succ n ih =>
    have bound := ih (g.next ptr)
    simp only [findMarker,TimeM.time_bind,probe_time,TimeM.time_tick]
    split
    · split
      · simp only [TimeM.time_pure]; omega
      split
      · simp only [TimeM.time_pure]; omega
      omega
    · simp only [TimeM.time_pure]; omega

def columnsOf (pub : Point → EndRow) (es : List End) :=
  (es.filterMap (fun e => crossingOf (ownerKey e))).map (fun q => ((pub q).addr,q.1))

def hitsColumn (sg : Signal) (x den : ℝ) := sg.crossing=true ∧ x*den=sg.left*den

theorem lookup_cons (i : End) (es : List End) (x : ℝ) (pos : 0<den)
    (hit : ∀q∈crossingOf (ownerKey i), ids (atGuard b q)=(pub q).addr) :
    firstAt x (columnsOf pub (i::es))=
      if hitsColumn (signal i) x den then some (ids (address b i)) else firstAt x (columnsOf pub es) := by
  cases i with
  | selected => simp [columnsOf,ownerKey,crossingOf,signal,hitsColumn]
  | equality e =>
    have mark := hit e.point rfl
    simp [columnsOf,firstAt,ownerKey,crossingOf,signal,hitsColumn,mul_left_inj' pos.ne',
      address,SiteEnd.point,mark]

end Spine
end DCH.Merger.ReversePatch

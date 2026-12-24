module

public import DCH.Merger.SearchSpineSeeds
public import DCH.Merger.Machine.StationNear
import Mathlib.Tactic

/-! Every link in the seed traversal is in the shared list. The
router uses only the two incident station records and the two source
anchors. All ordinary and reverse searches use these local bounds. -/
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

open PointerMachine ClipAccess
variable {guide : Stations.Guide} {nameAt : SiteEnd S T H → ℕ}
  {lo hi saved : Word} {left right saved' : Option Ref} {pins : Point → Ref}
  {contacts : SourceFace.Slots} {ps : List Point} {src : List Physical.Cell}
  {a₀ a₁ a₂ : Physical.Cell} {old : List CutGuard}

def load (g : Store) (read_ : SeedFields) (book : StationStore) (direction : Bool)
    (slots : Array ℕ) (a b : Word) (ll rr : Ref) (l r : Point) :
    TimeM ℕ (Option StationInput) := do
  TimeM.tick 28
  let .ptr low := a | return none
  let .ptr high := b | return none
  let some x := book low | return none
  let some y := book high | return none
  let out ← walkSeeds g read_ rr 26 ll
  let route := nearRoute direction slots x y l r
  pure (out.map fun seeds => ⟨route,x.seed,seeds⟩)

theorem load_eq {port : End → EndPort} {read_ : SeedFields} {slots : Array ℕ}
    (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point))
    (line : StationLine book nameAt port ss) (seeds : SameSeeds ss nameAt book read_) :
    load g read_ book d slots (.ptr (nameAt i)) (.ptr (nameAt j))
        (address w.point i) (address w.point j) l r' =
      nearStations book d slots (.ptr (nameAt i)) (.ptr (nameAt j)) l r' := by
  have bound_ := part.station_bound fr.edit fr.left fr.right fr.first fr.last fr.cuts
    fr.oldGP fr.oldDis fr.separate
  have eq := seed_walk (fuel:=26) (read_:=read_) (line.slice part).2.1 (live.adjacent fr shown)
    (fun _ m => seeds _ ((ss.index _).mp (Stations.interval_member part m))) (by omega)
  unfold load nearStations
  simp only [eq]
  rfl

end Spine
end DCH.Merger.ReversePatch

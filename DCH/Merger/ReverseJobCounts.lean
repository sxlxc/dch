module

public import DCH.Merger.CreateChangeSpacing
public import DCH.Merger.ReverseMarginRead
public import DCH.Merger.ReverseInterval
import Mathlib.Tactic

/-! Count only rows produced by the active splitters. Both children of an opened join are charged, and a suspended join contributes one cell. -/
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

theorem entries_append (s : HeldSites tab p q) (t : HeldSites tab q r) :
    (s.append t).entries.length=s.entries.length+t.entries.length := by
  induction s with
  | done => simp [HeldSites.append,HeldSites.entries]
  | step _ _ ih => simp only [HeldSites.append,HeldSites.entries,List.length_cons,ih]; omega

theorem kept {bands : List Inv} (saved : KeptPayloads tab bands s) :
    s.entries.length=bands.length := by
  induction saved with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem ordinary {bands : List Inv} {seed : PayloadState T}
    {array : AlignedArray (UpperChain (discretize S K)) p.point.1 q.point.1}
    (run : RefineOrdinary R p q seed array bands n) : bands.length≤n := by
  induction run with
  | empty => simp
  | pause => simp
  | cut _ _ _ _ _ _ _ _ _ _ _ ih jh => rw [List.length_append];omega

theorem joined {xs : List ℝ} {closed : SplitterJoin.Closed xs} {u w : PointCertificate T S K}
    {read : ℝ→SiteInput T} {full : Slice (SiteInput T)}
    {array : AlignedArray (UpperChain (discretize S K)) u.origin.1 w.origin.1}
    {ready : HeldSites tab (.selected u) (.selected w)}
    (run : JoinExecution closed u w read tab full array ready t time) : ready.entries.length≤time := by
  cases run with
  | pause => simp [HeldSites.entries]
  | split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one two _ _ _ _ _ first last =>
    rw [entries_append,kept one,kept two]
    have := ordinary first
    have := ordinary last
    omega

theorem processed {a b : SiteEnd V S K} {cell : HeldCell source a b}
    {arr : AlignedArray (UpperChain (discretize S K)) p.point.1 q.point.1}
    (run : ProcessAnchor v d tab cell p q arr s time) : s.entries.length≤time := by
  cases run with
  | numeric log _ call => rw [kept log.retained]; exact ordinary call
  | resumed _ _ _ _ call => exact joined call

end ReverseJobs

end DCH.Merger

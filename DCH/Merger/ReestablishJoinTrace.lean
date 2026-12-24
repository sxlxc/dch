module

public import DCH.Merger.ReestablishHeld
public import DCH.Merger.ReverseRefine
import Mathlib.Tactic

/-! Keep the actual splitter input and its two possible answers.
Each stored child is paired with its own payload execution, including
the two inclusive occurrences of the same pivot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "C" => PointCertificate T S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T (discretize S K)
variable {xs : List ℝ} {closed : SplitterJoin.Closed xs} {p q : PointCertificate T S K}
  {read : ℝ→SiteInput T} {full : Slice (SiteInput T)}

structure JoinQuery (closed : SplitterJoin.Closed xs) (p q : C) (read : ℝ→SiteInput T) where
  colors : ProtectedColoring xs.length
  sorted : xs.Pairwise (·<·)
  shrink : (TreeSplitter.Closed.joined closed).colors.Shrinks colors
  bits : SiteBits read p q xs colors

def JoinQuery.answer (a : JoinQuery closed p q read) : TreeSplitter.Answer ℝ xs :=
  ((TreeSplitter.Closed.joined closed).query a.sorted a.colors a.shrink).val

def JoinQuery.work (a : JoinQuery closed p q read) : ℕ :=
  let z := (closed.split a.colors a.shrink).val
  z.inspections+z.transfers

inductive JoinTrace (closed : SplitterJoin.Closed xs) (p q : C)
    (read : ℝ→SiteInput T) (tab : CandidateTable T) (full : Slice (SiteInput T)) :
    HeldSites tab (.selected p) (.selected q) → ℕ → List Ev → Prop
  | pause (a : JoinQuery closed p q read) (later : Closed ℝ xs)
      (said : a.answer=.pause later) (s : GapState read p q)
      (cols : s.keys=xs) (stored : HEq s.splitter later) (sep : p.right.1<q.left.1)
      (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame tab p.origin q.origin full)
      (keys : s.keys=full.items.map (fun u => u.p.1)) :
      JoinTrace closed p q read tab full (.step (.joined p q read s sep full rows frame keys) (.done _)) a.work []
  | split (a : JoinQuery closed p q read) (l : Open ℝ) (x : ℝ) (r : Open ℝ)
      (said : a.answer=.split l x r) (v : C) (i : ℕ) (inside : i<full.size)
      (org : v.origin=(read x).p) (sel : (full.get i inside).p=v.origin)
      (rankL : l.ends.size=i+1) (rankR : r.ends.size=full.size-i)
      (sepL : p.right.1<v.left.1) (sepR : v.right.1<q.left.1)
      (left : JoinedArm tab p v (full.left (i+1) inside)) (right : JoinedArm tab v q (full.right (i+1) inside))
      (head : HeldSites tab (.selected p) (.selected v)) (tail : HeldSites tab (.selected v) (.selected q))
      (one : KeptPayloads tab left.bands head) (two : KeptPayloads tab right.bands tail) :
      JoinTrace closed p q read tab full (head.append tail) (a.work+left.work+right.work)
        (left.events++PhaseEvent.selected p.origin.1 q.origin.1 (read x) v::right.events)

theorem JoinedArm.keep {s : Slice (SiteInput T)} (arm : JoinedArm tab p q s) :
    ∃ready : HeldSites tab (.selected p) (.selected q),KeptPayloads tab arm.bands ready ∧
      ready.energy=(arm.bands.map StoredBand.credit).sum ∧ ready.origins=storedOrigins arm.bands := by
  obtain ⟨ready,kept,bank⟩ := arm.saved.keep_payloads arm.frames
  exact ⟨ready,kept,bank.trans (congrArg List.sum (arm.run.open_credits (fun _ => rfl))),kept.origins⟩

end DCH.Merger

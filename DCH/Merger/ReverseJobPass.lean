module

public import DCH.Merger.ReverseJobMargins
public import DCH.Merger.Machine.ReverseCoreCall
import Mathlib.Tactic

/-! Execute the ordered reverse Create Shortcuts queue from the phase-II scans, including the two partially visited wings. -/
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

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
open ShortcutRuns (JumpTable)
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {count : ℕ} {patch : ArchivePatch part ss count}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {old : List CutGuard} {edge : Fields} {links : CutGuard → ShortcutRuns.Links} {N : Finset Shortcut}

structure Sweep where
  jobs : List Job
  setup : ℕ

def Sweep.call (s : Sweep) (edge : Fields) (links : CutGuard → ShortcutRuns.Links) : TimeM ℕ (List CutPatch × Fields) := do
  TimeM.tick s.setup
  changes edge links s.jobs

def Supplied (phase : PhaseStream patch arr phaseWork) (v : SpliceView)
    (prior : Opposite (K:=K) source hist.bands) (tab : CandidateTable T) (js : List Job) :=
  ∃inner : Opposite (K:=K) tab (closedBands phase.raw),
    Windows v i₀.point j₀.point prior.blocks (SiteBand.fuse phase.raw) inner.blocks js

structure Run (phase : PhaseStream patch arr phaseWork) (v : SpliceView)
    (prior : Opposite (K:=K) source hist.bands) (rev : Opposite (K:=K) tab ss.bands)
    (blocks : List Block) (old : List CutGuard) (edge : Fields) (links : CutGuard → ShortcutRuns.Links)
    (sweep : Sweep) (N : Finset Shortcut) : Prop where
  queue : Queue blocks sweep.jobs sweep.setup
  supplied : Supplied phase v prior tab sweep.jobs
  sub : blocks <:+: rev.blocks
  installed : Repaired T S K N (fields rev.selections rev.crossings) (reverseZone S T H)
    old sweep.jobs (sweep.call edge links).ret
  paid : (sweep.call edge links).time+46400*columnPotential S T ≤
    372800*phaseWork+46400*columnPotential S V+143200*v.fresh.length+68568001

theorem execute (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks)
    (sub : blocks <:+: rev.blocks) (store : ExtentStore T S K old edge)
    (jump : JumpTable S old links) : ∃sweep N,Run phase v prior rev blocks old edge links sweep N := by
  obtain ⟨encode,inner,last_,lookup,steps,ticks,estimate,_,scan,ends,_,cost⟩ := pass
  obtain ⟨js,t,core,covered⟩ := core_jobs scan
  obtain ⟨ys,k,full,windows⟩ := margins core covered ends
  obtain ⟨order,valid⟩ := full.run.valid (Z:=reverseZone S T H) sub
  obtain ⟨⟨N,installed⟩,paid⟩ := changes_run valid order store jump
  refine ⟨⟨ys,k⟩,N,full.run,⟨inner,windows⟩,sub,installed,?_⟩
  have bill := full.paid
  unfold total at bill
  simp only [Sweep.call,TimeM.time_bind,TimeM.time_tick]
  omega

end ReverseJobs

end DCH.Merger

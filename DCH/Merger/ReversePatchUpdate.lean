module

public import DCH.Merger.ReversePatchStream
import Mathlib.Tactic

/-! Update both threads from the changed ranges of the same edit. Their stored potential counts the two lengths symmetrically and also pays for phase-II column visits. -/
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



open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}

def reserve (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :=
  5*count path other+1450*columnPotential S T

theorem reserve_swap {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (ok : Exchange.Swapped ss rev next back) : reserve next back=reserve ss rev := by
  rw [reserve,reserve,count_swap ok,columnPotential_swap]

def Update (a b : Twin) (hist : Sites table a₀ b₀) (prior : Opposite (K:=K) source hist.bands)
    (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands) (m n work : ℕ) :=
  ∃t₁ t₂,Rewrite a.front b.front hist.slots ss.slots m t₁ ∧
    Rewrite a.back b.back (flat prior.blocks) (flat rev.blocks) n t₂ ∧
    work=t₁+t₂+8

theorem Update.paid {a b : Twin} {m : ℕ}
    (run : Update a b hist prior ss rev m n time) :
    time+5*count ss rev≤5*count hist prior+25*(m+n)+22 := by
  obtain ⟨i,j,forward,reverse,rfl⟩ := run
  have x := forward.paid
  have y := reverse.paid
  simp only [count,held,List.length_map]
  omega

theorem update {a : Twin} (initial : a.Valid hist prior) {m : ℕ}
    (left : Change hist.slots ss.slots m)
    (right : Change (flat prior.blocks) (flat rev.blocks) n) :
    ∃b time,Update a b hist prior ss rev m n time ∧ b.Valid ss rev := by
  have one : Links.Valid a.front (hist.slots.map ready) := by rw [ordinary]; exact initial.1
  obtain ⟨f,i,forward,good⟩ := rewrite_run one (by rw [ordinary]; exact slots_unique ss) left
  rw [ordinary] at good
  obtain ⟨g,j,reverse,done_⟩ := rewrite_run initial.2 (held_unique ss rev) right
  exact ⟨⟨f,g⟩,_,⟨i,j,forward,reverse,rfl⟩,good,done_⟩

theorem update_pass {a : Twin} (initial : a.Valid hist prior) {m : ℕ}
    (left : Change hist.slots ss.slots m)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks) :
    ∃b time n,Update a b hist prior ss rev m n time ∧ b.Valid ss rev ∧
      time+reserve ss rev≤reserve hist prior+25*m+11650*phaseWork+4475*v.fresh.length+2142772 := by
  obtain ⟨n,right,bound⟩ := writes pass
  obtain ⟨b,time,run,next⟩ := update initial left right
  refine ⟨b,time,n,run,next,?_⟩
  have used := run.paid
  unfold reserve
  omega

end ReversePatch
end DCH.Merger

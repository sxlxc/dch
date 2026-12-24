module

public import DCH.Merger.ReversePatchPass
public import DCH.Merger.ReversePatchUnique
import Mathlib.Tactic

/-! Pay for the reverse thread from the actual second pass. Its stored credit pays for removing old records. The caller supplies the two boundary links when performing the splice. -/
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
  {prior : Opposite (K:=K) source hist.bands} {count : ℕ} {patch : ArchivePatch part ss count}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}

namespace Links
def empty : Store := ⟨fun _ => none,fun _ => none,fun _ => none⟩

theorem build (xs : Tape) (unique : (refs xs).Nodup) :
    Valid (insert empty none none xs).ret xs ∧
    (insert empty none none xs).time+5*xs.length=17*xs.length+4 := by
  have vacant : Holds empty ([]++[]) := by simp [Holds,empty]
  have parts := pieces (xs:=[]) (ys:=xs) (zs:=[]) (by simpa using unique)
  have full := holds_insert (l:=none) (r:=none) vacant parts
  exact ⟨⟨unique,by simpa only [Holds,List.nil_append,List.append_nil] using full,path_insert _ _ _ unique (disjoint_header _) (disjoint_header _)⟩,
    by rw [insert_time]; omega⟩

end Links

def credit (S V : Finset Point) (xs : Tape) := 5*xs.length+986*columnPotential S V

theorem execute (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks)
    {g : Links.Store} (start : Links.Valid g (flat prior.blocks)) :
    ∃(h : Links.Store) (work n : ℕ),
      Links.Splice g h (flat prior.blocks) (flat rev.blocks) n work ∧
      Links.Valid h (flat rev.blocks) ∧
      n+58*columnPotential S T≤466*phaseWork+58*columnPotential S V+179*v.fresh.length+85710 ∧
      work+credit S T (flat rev.blocks)≤credit S V (flat prior.blocks)+
        7922*phaseWork+3043*v.fresh.length+1457076 := by
  obtain ⟨n,change,bound⟩ := writes pass
  obtain ⟨h,work,run,later⟩ := Links.splice start (archive_unique ss rev) change
  refine ⟨h,work,n,run,later,bound,?_⟩
  have cost := run.paid
  unfold credit
  omega

end ReversePatch
end DCH.Merger

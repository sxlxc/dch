module

public import DCH.Merger.ReversePatchUpdate
public import DCH.Merger.CreateRetainReverse
import Mathlib.Tactic

/-! Transport the linked threads through a renewal of shortcut families. Ordered agreement is used for both the handles and their count. -/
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



open Historical.Preserves

variable {N M : Finset Shortcut} {b : Twin}
  {x₀ y₀ : SiteEnd S T M} {fwd : Sites table x₀ y₀}
  {opp : Opposite (K:=N) tab fwd.bands}

theorem same {before : List (HeldSegment S K source)} {after : List (HeldSegment S N tab)}
    (kept : after.map heldCode=before.map heldCode) :
    flat after=flat before := by
  rw [←flatten after,←flatten before]
  exact congrArg (fun codes : List ReverseCode => codes.flatMap fun x => x.2.2) kept

theorem carry (valid : b.Valid ss rev) (front : fwd.slots=ss.slots)
    (back : opp.blocks.map heldCode=rev.blocks.map heldCode) :
    b.Valid fwd opp ∧ reserve fwd opp=reserve ss rev := by
  simp only [Twin.Valid,reserve,count,held,front,same back]
  exact ⟨valid,trivial⟩

theorem create_bound (path : Sites table u w) (other : Opposite (K:=K) tab path.bands)
    (vol : ArchiveSpace.volume path other≤12*n) (src : S.card+T.card≤n) :
    (create path.slots (flat other.blocks)).time+reserve path other≤4650*n+16 := by
  have rows := (count_le path other).trans vol
  have store := columnPotential_le S T
  have used : (create path.slots (flat other.blocks)).time+5*count path other=25*count path other+16 :=
    (created path other).2
  rw [reserve]
  omega

theorem reserve_bound (path : Sites table u w) (other : Opposite (K:=K) tab path.bands)
    (vol : ArchiveSpace.volume path other≤12*n) (src : S.card+T.card≤n) :
    reserve path other≤4410*n := by
  have rows := (count_le path other).trans vol
  have store := columnPotential_le S T
  rw [reserve]
  omega

end ReversePatch
end DCH.Merger

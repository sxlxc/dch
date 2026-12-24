module

public import DCH.Merger.ReestablishReverseWing
import Mathlib.Tactic

/-! Track the identities of the stored reverse splitters through
an archive concatenation. Equal energy alone cannot identify the
actual output of the second pass. -/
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

structure HeldSegment (S : Finset Point) (K : Finset Shortcut) (tab : CandidateTable T) where
  a : EdgeEquality T S K
  b : EdgeEquality T S K
  cells : HeldSites tab (.equality a) (.equality b)

def Opposite.blocks {bs : List Bnd} : Opposite (K:=K) tab bs → List (HeldSegment S K tab)
  | .done => []
  | .forward _ _ tail => tail.blocks
  | .reverse _ _ a b _ _ cells tail => ⟨a,b,cells⟩::tail.blocks

def HeldSegment.code (b : HeldSegment S K tab) : ReverseCode :=
  (b.a.point,b.b.point,Historical.ReverseWing.tokens b.cells)

theorem Opposite.block_codes {bs : List Bnd} (s : Opposite (K:=K) tab bs) :
    s.blocks.map HeldSegment.code=s.codes := by
  induction s <;> simp_all [Opposite.blocks,Opposite.codes,HeldSegment.code]

theorem Opposite.append_blocks {bs cs : List Bnd} (s : Opposite (K:=K) tab bs)
    (t : Opposite (K:=K) tab cs) : (s.append t).blocks=s.blocks++t.blocks := by
  induction s <;> simp_all [Opposite.append,Opposite.blocks]

theorem Opposite.blocks_cast {bs cs : List Bnd} (eq : bs=cs) (s : Opposite (K:=K) tab cs) :
    (eq ▸ s : Opposite (K:=K) tab bs).blocks=s.blocks := by subst bs;rfl

theorem Opposite.no_blocks {bs : List Bnd} (s : Opposite (K:=K) tab bs) (eq : bs=[]) :
    s.blocks=[] := by subst bs;cases s;rfl

end DCH.Merger

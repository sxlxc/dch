module

public import DCH.Merger.ReverseJobWing
import Mathlib.Tactic

/-! The reverse list stores successive search handles, each with its two endpoints. The length counts handles, including suspended ones. -/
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



abbrev Slot := SearchSlot
abbrev Tape := List Slot

def flat (blocks : List Block) : Tape := blocks.flatMap fun b => tokens b.cells

theorem flat_append (l r : List Block) : flat (l++r)=flat l++flat r :=
  List.flatMap_append

theorem flat_cons (b : Block) (l : List Block) :
    flat (b::l)=tokens b.cells++flat l := rfl

theorem flat_single (b : Block) : flat [b]=tokens b.cells := by
  rw [flat_cons]
  exact List.append_nil _

theorem flatten (bs : List Block) :
    (bs.map HeldSegment.code).flatMap (fun b => b.2.2)=flat bs := by
  simp only [List.flatMap_map, HeldSegment.code, flat]

theorem keep (eq : blocks.map HeldSegment.code=was.map HeldSegment.code) :
    flat blocks=flat was := by rw [←flatten blocks,eq,flatten]

theorem tokens_append (s : HeldSites tab p q) (z : HeldSites tab q r) :
    tokens (s.append z)=tokens s++tokens z := by
  induction s with
  | done => rfl
  | step c _ ih => exact congrArg (_::·) (ih z)

theorem size (s : HeldSites tab p q) : (tokens s).length=s.entries.length := by
  induction s with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem fit (bill : portion s≤time) : (tokens s).length≤time := by
  rw [size]
  unfold portion at bill
  omega

/-- A cut is expressed at two saved links. The old and the new middle
are the only traversable ranges. Its two exteriors are shared. -/
structure Cut where
  front : Tape
  old : Tape
  fresh : Tape
  back : Tape

def Cut.before (c : Cut) := c.front++(c.old++c.back)
def Cut.after (c : Cut) := c.front++(c.fresh++c.back)

def Change (before after : Tape) (limit : ℕ) : Prop :=
  ∃ c : Cut, before=c.before ∧ after=c.after ∧ c.fresh.length≤limit

theorem Change.widen {l r : Tape} (change : Change l r n) (larger : n≤time) : Change l r time := by
  obtain ⟨c,old,new,h⟩ := change
  exact ⟨c,old,new,h.trans larger⟩

theorem Change.around {l r : Tape} (change : Change l r n) (a b : Tape) :
    Change (a++(l++b)) (a++(r++b)) n := by
  obtain ⟨c,rfl,rfl,h⟩ := change
  exact ⟨⟨a++c.front,c.old,c.fresh,c.back++b⟩,by simp [Cut.before],by simp [Cut.after],h⟩

end ReversePatch
end DCH.Merger

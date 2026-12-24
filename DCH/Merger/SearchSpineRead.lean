module

public import DCH.Merger.SearchSpineShape
public import DCH.Merger.ReversePatchCarry
import Mathlib.Tactic

/-! Collect Phase I handles one station at a time. Link the new Phase II packets as the segments are completed. The packet reader pays separately for every handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

def rows {u w : SiteEnd S T H} : Sites table u w → TimeM ℕ Tape
  | .done _ => do
    TimeM.tick 1
    return []
  | .step cell tail => do
    TimeM.tick 6
    let rest ← rows tail
    return cell.save rest

theorem rows_read (s : Sites table u w) :
    (rows s).ret=s.slots ∧ (rows s).time=6*s.records.length+1 := by
  induction s with
  | done => exact ⟨rfl,rfl⟩
  | step c tail ih =>
    simp only [rows,Sites.records,Sites.slots,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,
      TimeM.time_pure,TimeM.time_tick,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

/-- Read both fields and attach each handle before the previously
collected tail. The segment setup covers the end test. -/
def prepend : Tape → Tape → TimeM ℕ Tape
  | [],ys => pure ys
  | x::xs,ys => do
    TimeM.tick 3
    let t ← prepend xs ys
    return x::t

theorem prepend_read (xs ys : Tape) :
    (prepend xs ys).ret=xs++ys ∧ (prepend xs ys).time=3*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [prepend,List.cons_append,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_tick,
      TimeM.time_bind,TimeM.time_pure,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

/-- At the two boundaries there are at most four extra streams to
attach. The packet walk visits their individual cells. -/
def hook : List (HeldSegment S K tab) → TimeM ℕ Tape
  | [] => do
    TimeM.tick 24
    return []
  | b::tail => do
    TimeM.tick 6
    let rest ← hook tail
    prepend (ReverseWing.tokens b.cells) rest

theorem hook_read (bs : List (HeldSegment S K tab)) :
    (hook bs).ret=flat bs ∧ (hook bs).time=6*bs.length+3*(flat bs).length+24 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    simp only [hook,flat_cons,TimeM.ret_bind,TimeM.time_tick,TimeM.time_bind,
      List.length_cons,List.length_append,ih.1,ih.2,
      (prepend_read _ _).1,(prepend_read _ _).2]
    exact ⟨trivial,by omega⟩

theorem core_links {last : ColumnArray (UpperChain T)} {ps}
    (run : ProcessCore K S tab fetch back ps last blocks t) : blocks.length≤t := by
  induction run with
  | done => exact Nat.zero_le _
  | forward => omega
  | reverse => rw [List.length_cons]; omega

def credit (s : Sites table u w) (r : Opposite (K:=K) tab s.bands) :=
  5*count s r+2784*columnPotential S T

theorem credit_turn {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (ok : Exchange.Swapped ss rev next back) : credit next back=credit ss rev := by
  rw [credit,credit,count_swap ok,columnPotential_swap]

theorem credit_bound (s : Sites table u w) (r : Opposite (K:=K) tab s.bands)
    (vol : ArchiveSpace.volume s r≤12*n) (src : S.card+T.card≤n) : credit s r≤8412*n := by
  have records := (count_le s r).trans vol
  have columns := columnPotential_le S T
  unfold credit
  omega

end Spine
end DCH.Merger.ReversePatch

module

public import DCH.Merger.SearchSpineKeepBits
public import DCH.Merger.SearchSpineLostUpdate
import Mathlib.Tactic

/-! Partition the cells actually released by the splice. Filtering
uses only the bit on each released record. The unvisited portion serves
as a proof of preservation and is never supplied to the filter. -/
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

open ReverseWing Links
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}
variable {bits : SideBits} {d left right : Bool}

variable {active fixed : Tape} {newBits : SideBits}

def takeSide (d : Bool) (bits : SideBits) : Tape → TimeM ℕ Tape
  | [] => do TimeM.tick 1; pure []
  | x::tail => do
    TimeM.tick 7
    let rest ← takeSide d bits tail
    pure (if bits (ref x)==d then x::rest else rest)

theorem take_side (d : Bool) (bits : SideBits) (xs : Tape) :
    (takeSide d bits xs).ret=RemovedFrom bits d xs ∧
    (takeSide d bits xs).time=7*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [takeSide,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure,
      ih.1,ih.2,RemovedFrom,List.filter_cons,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem Divides.pieces (marked : Divides bits d xs ys)
    (before : k.before.Perm (xs++ys)) :
    xs.Perm (RemovedFrom bits d k.old++RemovedFrom bits d (kept k)) := by
  have split := marked.removed ((before_kept k).symm.trans before)
  rw [RemovedFrom,List.filter_append] at split
  exact split.symm

theorem Divides.fresh (marked : Divides newBits d xs ys)
    (after : k.after.Perm (xs++ys)) (emitted : k.fresh.Perm (active++fixed))
    (written : Divides newBits d active fixed)
    (same : ∀x∈kept k,newBits (ref x)=bits (ref x)) :
    xs.Perm (active++RemovedFrom bits d (kept k)) := by
  have split := marked.removed ((after_kept k).symm.trans after)
  rw [RemovedFrom,List.filter_append] at split
  have field : RemovedFrom newBits d (kept k)=RemovedFrom bits d (kept k) := by
    apply List.filter_congr
    intro x m
    rw [same x m]
  exact split.symm.trans ((written.removed emitted).append (List.Perm.of_eq field))

theorem Divides.paired (cv : Cover hist prior k.before)
    (old : Divides bits d hist.slots (held prior)) (after : Cover ss rev k.after)
    (marked : Divides newBits d ss.slots (held rev))
    (emitted : k.fresh.Perm (active++fixed))
    (written : Divides newBits d active fixed)
    (same : ∀x∈kept k,newBits (ref x)=bits (ref x)) :
    hist.slots.Perm (RemovedFrom bits d k.old++RemovedFrom bits d (kept k)) ∧
    (held prior).Perm (RemovedFrom bits (!d) k.old++RemovedFrom bits (!d) (kept k)) ∧
    ss.slots.Perm (active++RemovedFrom bits d (kept k)) ∧
    (held rev).Perm (fixed++RemovedFrom bits (!d) (kept k)) :=
  ⟨old.pieces cv.2,old.flip.pieces (cv.2.trans List.perm_append_comm),
    marked.fresh after.2 emitted written same,marked.flip.fresh (after.2.trans List.perm_append_comm)
      (emitted.trans List.perm_append_comm) written.flip same⟩

end Spine
end DCH.Merger.ReversePatch

module

public import DCH.Merger.SearchSpineLostTables
import Mathlib.Tactic

/-! Renew the lost-equality entries on both inputs, using only the
retired cells and the two emitted tapes. The source, direction and
crossing reference all come from those streams. -/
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

variable {lo hi : Point}
open ReverseJobs

variable {faces updated : EdgeFields} {regs : LostTables}
local notation "inside_" => interior patch.window.live
local notation "win_" => Window a₀.point b₀.point i₀.point j₀.point
  (inward v false i₀.point) (inward v true j₀.point) k

def refreshSlots (d : Bool) (g h : Store) (faces updated : EdgeFields)
    (regs : LostTables) (spent front back : Tape) : TimeM ℕ LostTables := do
  TimeM.tick 8
  let left ← takeSide d regs.bits spent
  let right ← takeSide (!d) regs.bits spent
  let b ← stamp d regs.bits front back
  let u ← restore regs.moving g faces.moving right h updated.moving back
  let w ← restore regs.fixed g faces.fixed left h updated.fixed front
  return ⟨b,u,w⟩

theorem refresh_cost : (refreshSlots d g h faces updated regs xs ys zs).time≤
    190*xs.length+93*(ys.length+zs.length)+28 := by
  have l : (takeSide d regs.bits xs).ret.length≤xs.length :=
    (congrArg List.length (take_side ..).1).trans_le RemovedFrom.length
  have r : (takeSide (!d) regs.bits xs).ret.length≤xs.length :=
    (congrArg List.length (take_side ..).1).trans_le RemovedFrom.length
  simp only [refreshSlots,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,(take_side ..).2,
    stamp,(tag_writes ..).1]
  have first := restore_cost (reg:=regs.moving) (g:=g) (h:=h) (fields:=faces.moving)
    (newFaces:=updated.moving) (old:=(takeSide (!d) regs.bits xs).ret) (fresh:=zs)
  have last := restore_cost (reg:=regs.fixed) (g:=g) (h:=h) (fields:=faces.fixed)
    (newFaces:=updated.fixed) (old:=(takeSide d regs.bits xs).ret) (fresh:=ys)
  omega

theorem Indexed.refresh (ok : Indexed d g faces regs hist prior)
    (fr : FringeInput part prior v lo hi T) (phase : PhaseStream patch arr phaseWork)
    (reached : patch.old.Reached lo hi)
    (win : win_) (before : Cover hist prior k.before) (after : Cover ss rev k.after)
    (vg : Valid g k.before) (vh : Valid h k.after)
    (image : k.fresh.Perm (patch.window.live.slots++zs)) (sub : zs⊆held rev)
    (once : Unique ((held rev).flatMap (hits h updated.moving)) ∧
      Unique (ss.slots.flatMap (hits h updated.fixed)))
    (moving : OffWindow b₀.point inside_ faces.moving updated.moving)
    (fixed : OffWindow b₀.point inside_ faces.fixed updated.fixed) :
    let result := refreshSlots d g h faces updated regs k.old patch.window.live.slots zs
    Indexed d h updated result.ret ss rev ∧ result.time≤190*k.old.length+93*k.fresh.length+28 := by
  obtain ⟨one,two⟩ := once
  obtain ⟨_,issued,same⟩ := stamp_fresh k regs.bits d image after.1
  have now := win.update_bits patch before after ok.divides image sub
  obtain ⟨oldA,oldB,newA,newB⟩ := Divides.paired before ok.divides after now image issued same
  refine ⟨?_,?_⟩
  · simp only [refreshSlots,TimeM.ret_bind,TimeM.ret_pure,(take_side ..).1]
    refine ⟨now,ok.moving.update oldB newB ok.one one ?_,ok.fixed.update oldA newA ok.two two ?_,one,two⟩
    · exact fun _ m => win.hits phase reached fr.left fr.right before after vg vh moving
        (List.mem_filter.mp m).1
    · exact fun _ m => win.hits phase reached fr.left fr.right before after vg vh fixed
        (List.mem_filter.mp m).1
  · rw [image.length_eq,List.length_append]
    exact refresh_cost

end Spine
end DCH.Merger.ReversePatch

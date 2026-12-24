module

public import DCH.Merger.SearchSpineUnchanged
import Mathlib.Tactic

/-! Two source fields per direction are populated from one pair of
ordered interval streams. A side change only exchanges the roots. -/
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

structure EdgeFields where
  moving : Ref → EndRow
  fixed : Ref → EndRow

def EdgeFields.turn (q : EdgeFields) : EdgeFields := ⟨q.fixed,q.moving⟩

structure LostTables where
  bits : SideBits
  moving : LostStore
  fixed : LostStore

def LostTables.turn (q : LostTables) : LostTables := ⟨q.bits,q.fixed,q.moving⟩

variable {faces updated : EdgeFields} {regs : LostTables}

structure Indexed (d : Bool) (g : Store) (faces : EdgeFields)
    (regs : LostTables) (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands) : Prop where
  divides : Divides regs.bits d ss.slots (held rev)
  moving : Registered faces.moving g (held rev) regs.moving
  fixed : Registered faces.fixed g ss.slots regs.fixed
  one : Unique ((held rev).flatMap (hits g faces.moving))
  two : Unique (ss.slots.flatMap (hits g faces.fixed))

theorem Indexed.flip (ok : Indexed d g faces regs ss rev)
    {next : Sites tab p q} {inv : Opposite (K:=H) table next.bands}
    (turn : Exchange.Swapped ss rev next inv) :
    Indexed (!d) g faces.turn regs.turn next inv := by
  obtain ⟨a,b⟩ := swapped turn
  constructor
  · rw [a,b]; exact ok.divides.flip
  · rw [b]; exact ok.fixed
  · rw [a]; exact ok.moving
  · rw [b]; exact ok.two
  · rw [a]; exact ok.one

def buildSlots (d : Bool) (g : Store) (faces : EdgeFields) (front back : Tape) :
    TimeM ℕ LostTables := do
  TimeM.tick 6
  let b ← stamp d (fun _ => false) front back
  let u ← startLost g faces.moving back
  let w ← startLost g faces.fixed front
  return ⟨b,u,w⟩

structure Faces (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (fields : EdgeFields) : Prop where
  moving : FaceIndex fields.moving w.point S T H
  fixed : FaceIndex fields.fixed w.point T S K

theorem Faces.flip (ok : Faces ss rev faces)
    {next : Sites tab p q} {inv : Opposite (K:=H) table next.bands}
    (turn : Exchange.Reoriented ss rev next inv) : Faces next inv faces.turn := by
  constructor
  · rw [turn.high]; exact ok.fixed
  · rw [turn.high]; exact ok.moving

theorem Faces.unique (ok : Faces ss rev faces) (ready : Exchange.Ready ss rev) (live : Resident g ss rev) :
    Unique ((held rev).flatMap (hits g faces.moving)) ∧
    Unique (ss.slots.flatMap (hits g faces.fixed)) := by
  obtain ⟨_,_,_,_,turn⟩ := ready.turn
  have rev_ := registered_once (live.turn turn.toSwapped) turn.valid.geometry (ok.flip turn).moving
  rw [(swapped turn.toSwapped).2] at rev_
  exact ⟨registered_once live ready.geometry ok.moving,rev_⟩

theorem build_slots (d : Bool) (ok : Faces ss rev faces) (ready : Exchange.Ready ss rev)
    (live : Resident g ss rev) :
    let out := buildSlots d g faces ss.slots (held rev)
    Indexed d g faces out.ret ss rev ∧ out.time≤93*count ss rev+16 := by
  obtain ⟨one,two⟩ := ok.unique ready live
  obtain ⟨xs,cv,_⟩ := live
  have mark := stamped (fun _ => false) d _ _ (ordered_split cv)
  have left := initialized one
  have right := initialized two
  simp only [buildSlots,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure]
  refine ⟨⟨mark.2.1,left.1,right.1,one,two⟩,?_⟩
  have ⟨a,b,c⟩ := And.intro mark.1 (And.intro left.2 right.2)
  unfold count
  omega

end Spine
end DCH.Merger.ReversePatch

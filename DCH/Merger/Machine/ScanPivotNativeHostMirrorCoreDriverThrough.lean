module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverBuilt
import Mathlib.Tactic

/-! Preserve the installed cursor and the original exit samples while installing other stations. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

variable {root cursor : Word} {base : Finset ℕ} {fee node : ℕ}



theorem Frame.trans (v : Frame base h k) (w : Frame base k j) : Frame base h j := by
  intro i live off f a r
  have e := v _ live off f a r
  exact w _ (Retained.read_live e) off _ _ e

/-- In a construction sweep we only overwrite the fields of later
left endpoints. The rest of the input and every private row survive. -/
structure SweepFrame (base : Finset ℕ) (h k : Storage) (done_ : ℕ) : Prop where
  private_ : Frame base h k
  slot : ∀f w,read h done_ f=some w → read k done_ f=some w
  sample : ∀w red,exitSample h w red → exitSample k w red

theorem SweepFrame.extend (ex : Physical.Extends h k) : SweepFrame base h k node :=
  ⟨fun _ _ _ _ _ => SourceSplice.Extends.read ex,fun _ _ => SourceSplice.Extends.read ex,
    fun _ _ => Beam.exit_grows (grow ex)⟩

theorem SweepFrame.placed {other : ℕ} (ch : Placed h k other) (mem : other∈base)
    (off : node≠other) : SweepFrame base h k node :=
  ⟨ch.privateRows mem,fun f _ r => (ch.frame _ (Retained.read_live r) f (.inl off)).trans r,
    fun _ _ => ch.exits⟩

theorem SweepFrame.trans (v : SweepFrame base h k node) (w : SweepFrame base k j node) :
    SweepFrame base h j node :=
  ⟨v.private_.trans w.private_,fun _ _ r => w.slot _ _ (v.slot _ _ r),
   fun _ _ r => w.sample _ _ (v.sample _ _ r)⟩

theorem Resident.through (res : Resident h base xs node p q ps ix spent)
    (ch : SweepFrame base h k node) : Resident k base xs node p q ps ix spent := by
  obtain ⟨old_,root,body,slot,park,frame⟩ := res.parked
  obtain ⟨a,b,snap,left,right⟩ := res.restart
  obtain ⟨i,ptr,x,y,z⟩ := snap.data
  have field := ch.slot 8 _ ptr
  have extra := res.extra i ptr
  have data := ch.private_ i (Retained.read_live x) extra
  refine ⟨res.loaded,⟨_,_,_,⟨ch.slot _ _ slot.start,ch.slot _ _ slot.base,ch.slot _ _ slot.body⟩,
    park,frame.trans ch.private_⟩,⟨a,b,⟨⟨i,field,data _ _ x,data _ _ y,data _ _ z⟩⟩,
      ch.sample _ _ left,ch.sample _ _ right⟩,?_⟩
  intro j eq
  exact (Word.ptr.inj (Option.some.inj (field.symm.trans eq))) ▸ extra

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

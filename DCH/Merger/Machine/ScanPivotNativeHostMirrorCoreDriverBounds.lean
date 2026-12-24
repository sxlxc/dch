module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverQuery
import Mathlib.Tactic

/-! The physical predecessor at a tier boundary belongs to the source segment and remains valid under disjoint node allocations. -/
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

private theorem links_more {f : Fin 9} (line : Links h f xs w) (ex : Physical.Extends h k) :
    Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨SourceSplice.Extends.read ex line.1,ih line.2⟩

theorem more (seg : Segment h xs) (ex : Physical.Extends h k) : Segment k xs := by
  obtain ⟨a,left⟩ := seg.forward
  obtain ⟨b,right⟩ := seg.back
  exact ⟨seg.unique,⟨a,links_more left ex⟩,⟨b,links_more right ex⟩⟩

theorem previous (seg : Segment h xs) (mem : member xs a) :
    member xs (move h xs true a) := by
  let s : Mem := ⟨fun i => match i.val with
    | 19 => .scalar 0
    | 137 => encode (pointer .high xs.head?)
    | 138 => encode (pointer .start xs.getLast?)
    | 147 => encode a
    | _ => .nil,h⟩
  exact (step_exec s true seg mem rfl ⟨rfl,rfl,rfl,rfl⟩).2

theorem previous_more (seg : Segment h xs) (mem : member xs a) (ex : Physical.Extends h k) :
    move k xs true a=move h xs true a := by
  cases a with
  | high | start => rfl
  | cell i =>
    by_cases eq : xs.head?=some i
    · simp [Shadow.move,tape,travel,eq]
    have ne : xs.reverse.getLast?≠some i := by simpa using eq
    obtain ⟨_,bk⟩ := seg.back
    obtain ⟨j,_,r⟩ := Shadow.interior bk (List.mem_reverse.mpr mem) ne
    simp [Shadow.move,tape,travel,eq,r,SourceSplice.Extends.read ex r]

def Covers (xs : List ℕ) (ps : List Ptr) := ∀p∈ps,member xs p

theorem Covers.parts {ls rs : List Ptr} (cover : Covers xs (ls++rs)) :
    Covers xs ls ∧ Covers xs rs :=
  ⟨fun p hp => cover p (List.mem_append_left _ hp),fun p hp => cover p (List.mem_append_right _ hp)⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

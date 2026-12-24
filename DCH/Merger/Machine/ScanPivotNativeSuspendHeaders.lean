module

public import DCH.Merger.Machine.ScanPivotNativeSuspendBases
public import DCH.Merger.Machine.ScanPivotNativeTrimHandoff
import Mathlib.Tactic

/-! The private header tags survive the source splice, publication and scratch writes. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


def HeaderFields (h k : Storage) (dir l r : ℕ) :=
  ∀i∈[dir,l,r],∀f : Fin 9,f=0 ∨ f=2 → ∀z,FingerTree.Code.read h i f=some z →
    FingerTree.Code.read k i f=some z

theorem edit_headers (step : Transition d a m u v n I dir l r A B es pre old post xs ids pkt) :
    HeaderFields a.heap v.heap dir l r := by
  intro i hi f hf z rd
  have prev := step.reg.header hi (f:=f) (by omega) rd
  exact (step.splice.field _ _ (.inr (by omega)) (.inr (by omega)) (.inr (by omega))).trans prev

namespace Compact.Zig.Trim
open March
variable {loc : Point → ℕ} {U : List Point}

theorem finish_headers (prev : HeaderFields h w.heap dir l r)
    (state : Staged (withMarker w dir loc U) I dir l r A B loc L)
    (frame : ∀i∈(withMarker w dir loc U).heap.keys,i∉I.visible.map loc →
      k.lookup i=(withMarker w dir loc U).heap.lookup i) :
    HeaderFields h k dir l r := by
  intro i hi f hf z rd
  have kept : FingerTree.Code.read (withMarker w dir loc U).heap i f=some z :=
    (read_set_other _ _ _ _ _ _ (.inr (by omega))).trans (prev i hi f hf z rd)
  have away : i∉I.visible.map loc := by
    intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    obtain ⟨nl,nr,nd⟩ := state.privateHeaders _ (state.mem_visible hq)
    simp [nl,nr,nd] at hi
  rw [FingerTree.Code.read,frame i (Retained.read_live kept) away]
  exact kept

end Compact.Zig.Trim

end DCH.JoinDelete.Physical.ForkPath.Borrowed

module

public import DCH.Merger.Machine.ScanPivotNativeRegionRetire
import Mathlib.Tactic

/-! A contact cannot serve guards separated by a visible sibling. Pair installation and pivot retirement therefore preserve every charged disjoint run. -/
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


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b u v : Point} {M : Mate}

theorem equal_contact (a : Public I d u) (b : Public I d y)
    (own : x∈I.side (!d)) (ca : Ceiling (I.side (!d)) u (some x))
    (cb : Ceiling (I.side (!d)) y (some x)) :
    Band I d u y := by
  intro z hz
  constructor
  · exact fun lt => (ca.excludes own hz.2 hz.1 a.2 lt).trans_lt cb.1
  · exact fun lt => (cb.excludes own hz.2 hz.1 b.2 lt).trans_lt ca.1

theorem detach_keeps (law : Law I f) (outside : p∈I.points) (old : f u=some x)
    (ne : u≠p) (diff : x≠p) : detach f p u=some x := by
  have off : f p≠some u := by
    intro h
    exact diff (Option.some.inj (old.symm.trans (law.close _ outside _ h).2))
  simp [detach,ne,off,old]

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem stable (old : Law I f) (after : Law I (enroll f q y))
    (hit : enroll f q y y=some q) (low : q.1≤y.1)
    (a : Public I d u) (outside : ¬Band I d p u)
    (pair : x∈prior f u) :
    spliced (enroll f q y) p L u=f u := by
  have p_ne : u≠p := fun eq => outside (eq ▸ Band.refl _)
  have y_ne : u≠y := fun eq => outside (eq ▸ e.pair e.away)
  have m := upperVertices_subset _ (mem_upperChain.mp a.2)
  have yh := upperVertices_subset _ (mem_upperChain.mp e.before_y.2)
  have qh := (after.close _ yh _ hit).1
  have ⟨own,cap⟩ := held e.prev_dis old a.1 pair
  have seen : f u=some x := (asc pair).1
  have xy : x≠y := Ne.symm (distinct e.prev_dis e.high own)
  have xp : x≠p := Ne.symm (distinct e.prev_dis e.legal.present own)
  have safe : u≠q ∧ x≠q := by
    obtain ⟨g,at_,self|contact⟩ := after.cap _ yh _ hit low
    · rw [self.1];exact ⟨y_ne,xy⟩
    · have same := Trim.unique_owner e.prev_dis at_ e.high
      have eq : g=(!d) := by rw [←same];simp
      subst g
      exact ⟨distinct e.prev_dis a.1 contact.1,fun id => outside ((e.pair e.away).trans
        (equal_contact e.before_y a own (id ▸ contact.2) cap))⟩
  have u₁ := detach_keeps old qh seen safe.1 safe.2
  have u₂ := detach_keeps (old.detach qh) yh u₁ y_ne xy
  have link : enroll f q y u=some x := by simp [enroll,safe.1,y_ne,u₂]
  have end_ := detach_keeps after (upperVertices_subset _ (mem_upperChain.mp e.legal.exposed)) link p_ne xp
  simp [spliced,fresh e.ok e.legal e.gone e.dis m,end_,seen]

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

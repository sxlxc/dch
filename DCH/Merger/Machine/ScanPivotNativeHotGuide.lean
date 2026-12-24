module

public import DCH.Merger.Machine.ScanPivotNativeFenceTotal
import Mathlib.Tactic

/-! A pre-existing right contact makes the advance an exact zero-step lookup. Reinstalling that pair changes no field. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem reenroll (old : Law I f) (vy : y∈I.visible) (hit : x∈f y) :
    enroll f x y=f := by
  obtain ⟨_,eq⟩ := old.close _ (upperVertices_subset _ (mem_upperChain.mp vy)) _ hit
  have same : f y=some x := hit
  funext u
  by_cases a : u=x
  · simp [enroll,a,eq]
  by_cases b : u=y
  · simp [enroll,b,same]
  simp [enroll,detach,a,b,eq,Ne.symm b]

theorem stationary (ok : I.Legal) (vis : y∈I.visible) (mx : x∈I.side g)
    (cap : Ceiling (I.side g) y (some x)) (path : Glide.Route I g y (some x) R j) :
    j=0 ∧ target R y=x := by
  cases path with
  | wide ge => exact (cap.1.not_ge ge).elim
  | climb _ walk =>
    cases walk with
    | stop => simp [target]
    | step cut yes _ => exact ((Bypass.test_iff vis (old_lower mx cap) cut ok).mpr cap ⟨_,rfl,yes⟩).elim

theorem warm (ok : I.Legal) (off : exclusive I) (old : Law I f)
    (cut : I.visible=left++p::y::right) (hp : p∈I.side d) (hy : y∈I.side d)
    (active : Memo.Active f y) (move : Anchor.Move I d p left (y::right) f F j) :
    F=f ∧ j=0 := by
  have ⟨vis,lt⟩ := advance_guard cut (show y∈(y::right).head? from rfl)
  have ne : y≠p := fun eq => lt.ne' (congrArg Prod.fst eq)
  cases move with
  | still wrong => exact False.elim (wrong ⟨_,rfl,hy⟩)
  | @glide z R _ at_ _ path =>
    obtain rfl : y=z := Option.some.inj at_
    obtain ⟨x,hit,low⟩ := active
    have link : f y=some x := hit
    obtain ⟨g,side,kind⟩ := old.cap _ (upperVertices_subset _ (mem_upperChain.mp vis)) _ hit low
    have eq := unique_owner off side hy
    have pair : g=(!d) := by rw [←eq];simp
    subst g
    rcases kind with ⟨self,empty⟩|⟨own,cap⟩
    · subst x
      have init := Anchor.prepare off old hp hy cut (by simp [cut]) vis lt
      generalize pos : cursor (Anchor.seeded I f left p) p y (I.side (!d))=edge at path
      have members := init.members
      rw [pos] at members
      cases path with
      | empty | wide =>
        exact ⟨reenroll old vis hit,rfl⟩
      | climb lt _ =>
        exact False.elim (lt.not_ge (empty _ (subset_upperClosure _
          (List.mem_toFinset.mpr (members _ rfl)))))
    · have cursor_ : cursor (Anchor.seeded I f left p) p y (I.side (!d))=some x := by
        rw [cursor,Anchor.seeded_y ne]
        simp [prior,link,Option.filter,cap.1]
      rw [cursor_] at path
      obtain ⟨rfl,end_⟩ := stationary ok vis own cap path
      rw [end_]
      exact ⟨reenroll old vis hit,rfl⟩

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

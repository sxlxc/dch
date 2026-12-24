module

public import DCH.Merger.Machine.ScanPivotNativeFenceShield
import Mathlib.Tactic

/-! When a mixed neighbor disappears, migrate its old guard's progress to the visible-source condition. All untouched strong contacts survive directly. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

namespace Loss

variable (e : Change I d p L left right)
include e

theorem rank (old : Law I f) (held_ : Anchored I d f F)
    (now : Hidden target_ (!d) z)
    (show_ : Public I (!d) u) (near : Band I (!d) u z)
    (lt : prefixLen (I.side (!(!d))) z<Glide.rank f u (I.side (!(!d)))) :
    prefixLen ((target_).side (!(!d))) z<Glide.rank F u ((target_).side (!(!d))) := by
  obtain ⟨x,hit,low⟩ := target_prior lt
  obtain ⟨own,cap⟩ := held e.off old show_.1 hit
  have hidden := not_public near (by simpa using own) low cap.1
  have same := held_ u show_ x hit hidden
  have found : prior F u=some x := by
    have pos : prior f u=some x := hit
    simpa only [prior,same] using pos
  simpa [Glide.rank,found] using rank_lt now.1 low

theorem mid (opened : Opened target_ d left fresh_ right)
    (law : Law I f) (stay : Anchored I d f F)
    (prev : Hidden I (!d) z) (now : Hidden target_ (!d) z)
    (mark : Middle I (!d) f z) : Middle target_ (!d) F z := by
  rcases mark with h|⟨inside,u,h⟩
  · have old := marked_inside h law e.off
    obtain ⟨u,h,near,lt⟩ := h
    by_cases keep : Guard target_ (!d) u
    · exact Or.inl ⟨u,keep,e.same h.1 prev now near,rank e law stay now h.1 near lt⟩
    · obtain ⟨x,hit,low⟩ := target_prior lt
      exact Or.inr ⟨e.persistent prev now old,
        visible e opened h near (low.trans (asc hit).2) keep⟩
  · exact Or.inr ⟨e.persistent prev now inside,u,h.other e⟩

theorem strong (law : Law I f) (stay : Anchored I d f F)
    (prev : Hidden I (!d) z) (now : Hidden target_ (!d) z)
    (mark : Late I (!d) f z) : Late target_ (!d) F z := by
  obtain ⟨u,h,near,lt⟩ := mark
  exact ⟨u,h.other e,e.same h.1 prev now near,rank e law stay now h.1 near lt⟩

theorem bound {P Q : Point → Prop}
    (pass : ∀z,Hidden I (!d) z → Hidden target_ (!d) z → P z → Q z) :
    (released target_ (!d) Q).card≤(released I (!d) P).card+L.length := by
  have sub : released target_ (!d) Q⊆released I (!d) P∪L.toFinset := by
    intro z hz
    by_cases fresh : z∈L
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr fresh)
    obtain ⟨m,n⟩ := mem_released.mp hz
    have prev := e.old_hidden m fresh
    exact Finset.mem_union_left _ (mem_released.mpr ⟨prev,fun h => n (pass z prev m h)⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

theorem cost (opened : Opened target_ d left fresh_ right) (law : Law I f)
    (stay : Anchored I d f F) :
    potential target_ (!d) F≤potential I (!d) f+800*L.length := by
  have a := e.outer_bound
  have b := bound (P:=Middle I (!d) f) (Q:=Middle target_ (!d) F) e (fun _ => mid e opened law stay)
  have c := bound (P:=Late I (!d) f) (Q:=Late target_ (!d) F) e (fun _ => strong e law stay)
  unfold potential middle late
  omega

end Loss

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

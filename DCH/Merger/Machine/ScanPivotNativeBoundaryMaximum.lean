module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryAccounting
import Mathlib.Tactic

/-! A replacement on either rightmost input point, with hidden same-side output, automatically preserves reserves usable by later requests. -/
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

namespace Zig.Boundary
open March Memo Trim Glide Region Anchor Relay Handoff
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {o c o' c' : Position} {a₀ a₁ : Marks}

def Maximal (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  (∀x∈I.side d,x.1≤p.1) ∧ Pure I d p L

theorem Maximal.at_edge (edit : Maximal I d p L) (legal : LegalReplace I d p L) : Edge I d p L := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  refine ⟨⟨_,_,cut,?_⟩,edit.2⟩
  rintro ⟨y,high,own⟩
  exact (advance_guard cut high).2.not_ge (edit.1 y own)

theorem maximal_of_extreme (ok : I.Legal) (legal : LegalReplace I d p [])
    (old : I.side d=U++[p]) (before : ∀q∈U.getLast?,q∈I.visible) : Maximal I d p [] := by
  refine ⟨?_,(extremal ok legal old before).2⟩
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [old] at inc ⊢
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact ((List.pairwise_append.mp inc).2.2 _ h _ List.mem_cons_self).le
  · rw [List.mem_singleton.mp h]


def Live (a : Marks) := ∀d,mark (a d)≠.done

theorem pack (move : Move I d p L (a₀ d) (a₀ (!d)) o c)
    (m : mark o≠.done) (n : mark c≠.done) :
    ∃a₁,Motion I d p L a₀ a₁ ∧ Live a₁ := by
  let a := fun g => if g=d then o else c
  refine ⟨a,?_,?_⟩
  · simpa [Motion,a] using move
  · intro g;unfold a;split <;> assumption

theorem Maximal.move (edit : Maximal I d p L) (legal : LegalReplace I d p L)
    (live : Live a₀) : ∃a₁,Motion I d p L a₀ a₁ ∧ Live a₁ := by
  obtain ⟨⟨left,right,cut,no⟩,single⟩ := edit.at_edge legal
  obtain ⟨step,parked,next⟩ := pause_step (a₀ d)
  by_cases trigger : Trigger I d left right
  · obtain ⟨u,low,y,high,h⟩ := trigger.points cut
    obtain ⟨P,rfl⟩ := List.getLast?_eq_some_iff.mp low
    obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp high
    exact pack (.handoff cut h.1 h.2.1 (.retain single step parked) (.inr ⟨live _,edit.1⟩))
      (next (live _)) (by intro e;cases e)
  · exact pack (.wait cut no trigger single) (next (live _))
      ((pause_step (a₀ (!d))).2.2 (live _))

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

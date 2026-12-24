module

public import DCH.Merger.Machine.ScanPivotNativeReboundAccounting
import Mathlib.Tactic

/-! At the exposed right end a pure deletion has just one active candidate. A visible same-side predecessor suppresses even that one. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Top (I : Inputs) (p : Point) (L : List Point) :=
  L=[] ∧ ∃left,I.visible=left++[p]

theorem classify (ok : I.Legal) (legal : LegalReplace I d p [])
    (view : Tie.Cut I d p [] U []) (cut : I.visible=left++[p]) :
    (∃b∈left.getLast?,b∈(I.replace d p []).side (!d)) ∨ Boundary.Pure I d p [] := by
  by_cases lo : ∃b∈left.getLast?,b∈(I.replace d p []).side (!d)
  · exact Or.inl lo
  have own : ∀q∈left.getLast?,q∈I.side d := by
    intro q m
    have vis : q∈I.visible := cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? m)
    exact (Swing.side_or vis).resolve_right (fun hit => lo ⟨_,m,by rw [Solo.other_after];exact hit⟩)
  have eq := Glide.own_prev ok legal view cut own
  exact .inr (Boundary.pure_slab ok legal view
    (fun _ m => cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? (eq ▸ m)))
    (by simp) (by simp))

theorem last (site : Slice J left arc right g P Q y) (high : J.visible.getLast?=some y) :
    J.side (!g)=Q++[y] := by
  obtain ⟨tail,eq⟩ := site.own
  have top := (lastAt_iff (S:=J.points) (p:=y)).mp high
  cases tail with
  | nil => exact eq
  | cons x xs =>
    have m : x∈J.side (!g) := eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have le := (top.2 x (Tangent.side_subset _ _ (List.mem_toFinset.mpr m))).1
    have inc := (BaseChain.of_canonical (site.ok.side_canonical (!g))).increasing
    rw [eq] at inc
    exact False.elim (le.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ List.mem_cons_self))

theorem start_signal (seed : Seeded J d U [] [] left arc right g Q y)
    (chain : J.side d=U) (high : J.visible.getLast?=some y)
    (mixed : ∃b∈left.getLast?,b∈J.side (!d)) :
    Rebound.Enabled J d g left (prefixOf J d g U [] []) Q U.dropLast.getLast? ∨
      Rebound.Last J d g left (prefixOf J d g U [] []) U.dropLast.getLast? := by
  by_cases same : d=g
  · exact .inr ⟨same,by simp [prefixOf,same,bounded],mixed⟩
  have id : g=(!d) := by cases d <;> cases g <;> first |rfl|contradiction
  subst g
  have eq : U=Q++[y] := by simpa [chain] using last seed.site high
  obtain ⟨b,hb,mem⟩ := mixed
  exact .inl ⟨⟨same,by simpa [prefixOf] using List.ne_nil_of_mem mem,_,hb,mem⟩,by simp [eq]⟩

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

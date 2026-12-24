module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteCall
import Mathlib.Tactic

/-! A deletion of either input maximum automatically falls into one of three directly costed branches. Hidden predecessors and changes of owner are allowed. -/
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

open Boundary
open Rebound (charge Special)
variable {a₀ a₁ : Marks}

def Maximum (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  L=[] ∧ ∀x∈I.side d,x.1≤p.1

theorem Maximum.cases (h : Maximum I d p L) (ok : I.Legal)
    (legal : LegalReplace I d p L) :
    Top I p L ∨ Special I d p L ∨ Maximal I d p L := by
  obtain ⟨rfl,high⟩ := h
  obtain ⟨U,V,view⟩ := Tie.split ok legal (by simp)
  have end_ : V=[] := by
    have ord := (BaseChain.of_canonical (ok.side_canonical d)).increasing
    rw [view.old] at ord
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    have own : x∈I.side d := view.old ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    exact (high _ own).not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hx)
  subst V
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  cases right with
  | nil => exact .inl ⟨rfl,_,cut⟩
  | cons y rest =>
    have vy := advance_guard cut (show y∈(y::rest).head? from rfl)
    have opp : y∈I.side (!d) := (Swing.side_or vy.1).resolve_left (fun m => vy.2.not_ge (high y m))
    by_cases low : ∃b∈left.getLast?,b∈I.side (!d)
    · obtain ⟨b,at_,own⟩ := low
      exact .inr (.inl (Special.maximal view cut at_ own opp))
    have owner : ∀q∈left.getLast?,q∈I.side d := by
      intro q m
      have vis : q∈I.visible := cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? m)
      exact (Swing.side_or vis).resolve_right (fun hit => low ⟨_,m,hit⟩)
    have eq := Glide.own_prev ok legal view cut owner
    exact .inr (.inr (maximal_of_extreme ok legal view.old
      (fun _ m => cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? (eq ▸ m)))))

theorem Receipt.bound (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    k≤(I.side (!d)).length ∧ j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧
      skipped⊆I.side (!d) ∧ ∀z∈skipped,z∉fresh_ := by
  rcases rc with ⟨_,_,_,rfl,rfl,rfl⟩|⟨_,step⟩
  · simp
  · exact step.bound ok old valid legal away dis

theorem Maximum.free (h : Maximum I d p L) (ok : I.Legal)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (rc : Receipt I d p L f wallet F new_ k j skipped) :
    k=0 ∧ j=0 ∧ charge (Special I d p L) skipped=0 := by
  rcases rc with ⟨_,_,_,rfl,rfl,rfl⟩|⟨no,step⟩
  · simp [charge]
  rcases (h.cases ok legal).resolve_left no with mode|maxD
  · obtain ⟨_,rfl,rfl⟩ := mode.free step away dis
    simp [charge,mode]
  obtain ⟨rfl,rfl,rfl⟩ := Boundary.free step legal (maxD.at_edge legal)
  simp [charge]

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

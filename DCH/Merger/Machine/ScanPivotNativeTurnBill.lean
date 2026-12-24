module

public import DCH.Merger.Machine.ScanPivotNativeTurnLedger
import Mathlib.Tactic

/-! Only the supplied packet and its two source neighbors can be inspected from the edited input. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

theorem side (split : J.side d=bounded U L V++V.tail) :
    ∀z∈U.dropLast.getLast?,z∈J.side d := by
  intro z hz
  rw [split,←split_bounded]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hz))

theorem Road.cap (s : Chosen J d U L V left arc right d P Q y)
    (walk : Road J left b arc right d P Q y j skipped)
    (split : J.side d=bounded U L V++V.tail)
    (hit : x∈clip U.dropLast.getLast? skipped) (own : x∈J.side d) :
    x∈slab U L V := by
  have all_ : x∈skipped := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset hit
  have member := s.cap _ (walk.ledger.members all_) own
  have here := side split
  rw [←split_bounded] at member split
  rcases List.mem_append.mp member with past|now
  · have inc := (BaseChain.of_canonical (s.site.ok.side_canonical d)).increasing
    rw [split] at inc
    obtain ⟨z,hz,ge⟩ := last_ge past (List.pairwise_append.mp (List.pairwise_append.mp inc).1).1
    have old : z∈J.side d := split ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? hz))
    exact False.elim (ge.not_gt (walk.above s.barrier here _ hit _ hz d old own))
  · exact now



theorem Road.paid (s : Chosen J d U L V left arc right d P Q y)
    (walk : Road J left b arc right d P Q y j skipped)
    (split : J.side d=bounded U L V++V.tail) :
    let scanned := clip U.dropLast.getLast? skipped
    scanned.length≤2+L.length+(due J d scanned).length := by
  let scanned := clip U.dropLast.getLast? skipped
  have old : scanned⊆skipped := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset
  have cover : scanned⊆slab U L V++due J d scanned := by
    intro x hx
    by_cases own : x∈J.side d
    · exact List.mem_append_left _ (walk.cap s split hx own)
    · have m := (List.mem_append.mp (walk.ledger.members (old hx))).resolve_left (fun h => own (s.site.candidates _ h))
      obtain ⟨_,cut⟩ := s.site.own
      have opp : x∈J.side (!d) := cut ▸ List.mem_append_left _ m
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true opp⟩)
  have nd : scanned.Nodup := (List.takeWhile_prefix _).sublist.nodup walk.ledger.unique
  have le := List.Nodup.length_le_of_subset nd cover
  rw [List.length_append] at le
  exact le.trans (Nat.add_le_add slab_size le_rfl)


end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

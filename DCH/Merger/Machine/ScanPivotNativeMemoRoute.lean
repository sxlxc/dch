module

public import DCH.Merger.Machine.ScanPivotNativeMemoConsult
import Mathlib.Tactic

/-! Opening a retained contact shortens only the untouched input. The former marker continues to fence the edited packet and its two neighbors. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f F : Mate} {cold_ : List Point}

inductive Route (J : Inputs) (f : Mate) (d : Bool) (U L V left arc right : List Point) (g : Bool)
    (Q : List Point) (y : Point) : List Point → List Point → Mate → Prop
  | direct (same : d=g) : Route J f d U L V left arc right g Q y (prefixOf J d g U L V) [] f
  | consult {P cold_ : List Point} {F : Mate} (diff : d≠g)
      (path : Lookup J f (left++arc) right g Q y P cold_ F) :
      Route J f d U L V left arc right g Q y (reduced left.getLast? y P) cold_ F

theorem route (old : Law J f) (s : Seeded J d U L V left arc right g Q y) :
    ∃P cold_ F,Route J f d U L V left arc right g Q y P cold_ F := by
  by_cases same : d=g
  · exact ⟨_,_,_,.direct same⟩
  have site := s.site
  simp only [prefixOf,same,↓reduceIte] at site
  obtain ⟨_,_,_,path⟩ := lookup old site
  exact ⟨_,_,_,.consult same path⟩

structure Chosen (J : Inputs) (d : Bool) (U L V left arc right : List Point)
    (g : Bool) (P Q : List Point) (y : Point) : Prop where
  site : Slice J left arc right g P Q y
  barrier : Stop J arc P Q U.dropLast.getLast?
  cap : ∀q∈P++Q,q∈J.side d → q∈bounded U L V

theorem Route.chosen (path : Route J f d U L V left arc right g Q y P cold_ F)
    (s : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail) :
    Chosen J d U L V left arc right g P Q y := by
  cases path with
  | direct => exact ⟨s.site,s.barrier,s.cap⟩
  | @consult R _ _ diff walk =>
    have site := (walk.head s.site.visible).slice s.site
    refine ⟨site,?_,?_⟩
    · intro z hz
      obtain ⟨mem,low⟩ := s.barrier _ hz
      have old : z∈J.side d := by
        rw [split,←split_bounded]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hz))
      have inQ := (List.mem_append.mp mem).resolve_left (fun h =>
        diff (unique_owner s.site.dis old (s.site.candidates _ h)))
      exact ⟨List.mem_append_right _ inQ,low⟩
    · intro x hx own
      have inQ := (List.mem_append.mp hx).resolve_left (fun h =>
        diff (unique_owner site.dis own (site.candidates _ h)))
      exact s.cap _ (List.mem_append_right _ inQ) own

theorem Route.next (path : Route J f d U L V left arc right g Q y P cold_ F)
    (s : Seeded J d U L V left arc right g Q y) (old : Law J f) : Law J F := by
  cases path with
  | direct => exact old
  | consult _ l => exact (l.next old s.site.visible s.site.own_y).1

theorem cap (s : Chosen J d U L V left arc right g P Q y)
    (walk : Trail J left arc right g P Q y skipped)
    (split : J.side d=bounded U L V++V.tail)
    (hit : x∈clip U.dropLast.getLast? skipped) (own : x∈J.side d) :
    x∈slab U L V := by
  have all_ : x∈skipped := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset hit
  have member := s.cap _ (walk.ledger.members all_) own
  rw [←split_bounded] at member split
  rcases List.mem_append.mp member with past|now
  · have inc := (BaseChain.of_canonical (s.site.ok.side_canonical d)).increasing
    rw [split] at inc
    obtain ⟨z,hz,ge⟩ := last_ge past (List.pairwise_append.mp (List.pairwise_append.mp inc).1).1
    have old : z∈J.side d := split ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? hz))
    exact False.elim (ge.not_gt (above walk s.barrier _ hit _ hz d old own))
  · exact now


end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

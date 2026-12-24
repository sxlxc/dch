module

public import DCH.Merger.Machine.ScanPivotNativeMemoRoute
import Mathlib.Tactic

/-! Miss visits and subsequent alternating scans are disjoint. A repeated hit owes no cold traversal, and a failed chord test on a hit excludes every remaining unedited row. -/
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

theorem Route.cold (path : Route J f d U L V left arc right g Q y P cold_ F)
    (s : Seeded J d U L V left arc right g Q y) :
    cold_.Nodup ∧ cold_⊆J.side (!d) ∧ cold_.Disjoint (P++Q) ∧ cold_.Disjoint (arc++[y]) := by
  cases path with
  | direct => simp
  | @consult R _ _ diff link =>
    cases link with
    | hit => simp
    | @miss cold_ _ walk =>
      have side : g=(!d) := by cases d <;> cases g <;> simp_all
      have cut := walk.best.1
      have ord := (BaseChain.of_canonical (s.site.ok.side_canonical g)).increasing
      have nd : (J.side g).Nodup := ord.imp (fun h eq => h.ne (congrArg Prod.fst eq))
      rw [cut,List.nodup_append] at nd
      have mem : cold_⊆J.side g := fun _ h => cut ▸ List.mem_append_right _ (List.mem_reverse.mpr h)
      have off (x : Point) (hx : x∈cold_) (u : x∈J.side (!g)) := distinct s.site.dis (mem hx) u rfl
      refine ⟨List.nodup_reverse.mp nd.2.1,side ▸ mem,?_,?_⟩
      · intro x h b
        rcases List.mem_append.mp b with m|m
        · have subset : reduced left.getLast? y R ⊆ R := by unfold reduced;split <;> simp
          exact nd.2.2 _ (subset m) _ (List.mem_reverse.mpr h) rfl
        · obtain ⟨_,own⟩ := s.site.own
          exact off _ h (own ▸ List.mem_append_left _ m)
      · intro x h b
        rcases List.mem_append.mp b with m|m
        · exact nd.2.2 _ ((walk.complete s.site.visible).covers s.site m (mem h)) _ (List.mem_reverse.mpr h) rfl
        · exact off _ h (List.mem_singleton.mp m ▸ s.site.own_y)

theorem paid (s : Chosen J d U L V left arc right g P Q y)
    (walk : Trail J left arc right g P Q y skipped)
    (split : J.side d=bounded U L V++V.tail) :
    let scanned := clip U.dropLast.getLast? skipped
    scanned.length≤2+L.length+(due J d scanned).length := by
  let scanned := clip U.dropLast.getLast? skipped
  have old : scanned⊆skipped := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset
  have cover : scanned⊆slab U L V++due J d scanned := by
    intro x hx
    by_cases own : x∈J.side d
    · exact List.mem_append_left _ (cap s walk split hx own)
    · have member := (walk.off_window x (old hx)).1
      rw [←side_union _ d] at member
      have opp := List.mem_toFinset.mp ((Finset.mem_union.mp member).resolve_left
        (fun h => own (List.mem_toFinset.mp h)))
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true opp⟩)
  have nd : scanned.Nodup := (List.takeWhile_prefix _).sublist.nodup walk.ledger.unique
  have le := List.Nodup.length_le_of_subset nd cover
  rw [List.length_append] at le
  exact le.trans (Nat.add_le_add slab_size le_rfl)

theorem invoice (path : Route J f d U L V left arc right g Q y P cold_ F)
    (s : Seeded J d U L V left arc right g Q y) (walk : Trail J left arc right g P Q y skipped) :
    let bill := cold_++due J d (clip U.dropLast.getLast? skipped)
    bill.Nodup ∧ bill⊆J.side (!d) ∧ bill.Disjoint (arc++[y]) := by
  let tail := due J d (clip U.dropLast.getLast? skipped)
  obtain ⟨nd,own,off,absent⟩ := path.cold s
  have inside : tail⊆skipped :=
    fun _ m => (List.takeWhile_prefix _).subset (List.mem_filter.mp m).1
  have nodup : tail.Nodup := ((List.takeWhile_prefix _).sublist.nodup walk.ledger.unique).filter _
  refine ⟨List.nodup_append.mpr ⟨nd,nodup,fun _ h _ m eq => off (eq ▸ h) (walk.ledger.members (inside m))⟩,
    fun _ h => (List.mem_append.mp h).elim (@own _) (fun m => of_decide_eq_true (List.mem_filter.mp m).2),?_⟩
  intro x hx m
  rcases List.mem_append.mp hx with early|late
  · exact absent early m
  rcases List.mem_append.mp m with start_|stop_
  · exact walk.ledger.excluded _ (inside late) start_
  · exact walk.site.off (List.mem_singleton.mp stop_ ▸ walk.ledger.members (inside late))

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

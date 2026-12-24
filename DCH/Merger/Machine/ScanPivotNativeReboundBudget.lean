module

public import DCH.Merger.Machine.ScanPivotNativeReboundArc
import Mathlib.Tactic

/-! Every forward move beyond the previous exposed contact is charged to a reported vertex or one extra terminal probe. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem cost (site : Slice J left arc right g P Q y)
    (single : arc⊆J.side g) (low : left.getLast?=some b) (owned : b∈J.side g)
    (path : Climb J g y b R j) :
    Head J g y R ∧ j≤arc.length+1 := by
  obtain ⟨best,fee⟩ := path.support site.visible site.ok (lower site low owned)
  refine ⟨best,?_⟩
  obtain ⟨x,hx⟩ := Handoff.endpoint path
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨tail,cut⟩ := best.part
  have ord := (BaseChain.of_canonical (site.ok.side_canonical g)).increasing
  rw [cut] at ord
  have nd : T.Nodup := (List.pairwise_append.mp (List.pairwise_append.mp ord).1).1.imp
    (fun h e => h.ne (congrArg Prod.fst e))
  let past := (J.side g).filter (fun q => decide (q.1<b.1))
  have sub : T⊆past++b::arc := by
    intro z hz
    have m := best.members (List.mem_append_left _ hz)
    rcases lt_trichotomy z.1 b.1 with lt|eq|gt
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨m,decide_eq_true lt⟩)
    · exact List.mem_append_right _ (List.mem_cons.mpr (.inl
        (upperVertex_x_injective (Region.member site.ok m) (Region.member site.ok owned) eq)))
    · exact List.mem_append_right _
        (List.mem_cons_of_mem _ (overlap site single low owned best hz gt))
  have cap := List.Nodup.length_le_of_subset nd sub
  simp only [List.length_append,List.length_cons,List.length_nil,past,prefixLen] at cap fee
  omega

theorem short (site : Slice J left arc right g P Q y) (single : arc⊆J.side g)
    (low : left.getLast?=some b) (owned : b∈J.side g) (best : Head J g y (R++[x]))
    (walk : Trail J left arc right g (R++[x]) Q y skipped)
    (tag : Stop J arc (R++[x]) Q barrier) (mark : Q.getLast?=barrier) :
    (clip barrier skipped).length≤1 := by
  have sub : clip barrier skipped⊆[x] := by
    intro z hz
    have mem := (List.takeWhile_prefix _).subset (show z∈clip barrier skipped from hz)
    rcases List.mem_append.mp (walk.ledger.members mem) with m|m
    · rcases List.mem_append.mp m with early|last
      · exact False.elim (walk.ledger.excluded _ mem
          (overlap site single low owned best early (walk.ledger.low _ mem _ low)))
      · exact last
    obtain ⟨tail,eq⟩ := site.own
    have ord := (BaseChain.of_canonical (site.ok.side_canonical (!g))).increasing
    rw [eq] at ord
    obtain ⟨q,last,le⟩ := Trim.last_ge m (List.pairwise_append.mp ord).1
    have own : q∈J.side (!g) := eq ▸ List.mem_append_left _ (List.mem_of_getLast? last)
    have ownZ : z∈J.side (!g) := eq ▸ List.mem_append_left _ m
    exact False.elim (le.not_gt (above walk tag _ hz _ (mark.symm.trans last) _ own ownZ))
  exact List.Nodup.length_le_of_subset ((List.takeWhile_prefix _).sublist.nodup walk.ledger.unique) sub

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

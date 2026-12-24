module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteTop
import Mathlib.Tactic

/-! When the predecessor is already exposed the clipped ledger has length at most one. Otherwise the new marker test switches direction. -/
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

theorem pure_short (seed : Seeded J d U [] [] left arc right g Q y)
    (chain : J.side d=U) (single : ∀q∈arc++[y],q∉J.side d)
    (walk : Trail J left arc right g (prefixOf J d g U [] []) Q y skipped) :
    (clip U.dropLast.getLast? skipped).length≤1 := by
  have same : g=d := by
    by_contra ne
    have id : (!g)=d := by cases g <;> cases d <;> first |rfl|contradiction
    exact single y (by simp) (id ▸ seed.site.own_y)
  subst g
  have old := Boundary.narrow walk (fun _ h => single _ (List.mem_append_left _ h))
  have split : J.side d=bounded U [] []++([].tail : List Point) := by simp [bounded,chain]
  have sub : clip U.dropLast.getLast? skipped⊆U.getLast?.toList := by
    intro x hx
    have hit := old ((List.takeWhile_prefix _).subset (show x∈clip U.dropLast.getLast? skipped from hx))
    simpa [slab] using Trim.cap seed walk split hx hit
  have nd : (clip U.dropLast.getLast? skipped).Nodup :=
    (List.takeWhile_prefix _).sublist.nodup walk.ledger.unique
  exact (List.Nodup.length_le_of_subset nd sub).trans (by cases U.getLast? <;> simp)

theorem scan (seed : Seeded J d U [] [] left arc right g Q y)
    (chain : J.side d=U) (high : J.visible.getLast?=some y)
    (signal_ : (∃b∈left.getLast?,b∈J.side (!d)) ∨ ∀q∈arc++[y],q∉J.side d)
    (walk : Trail J left arc right g (prefixOf J d g U [] []) Q y skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left (prefixOf J d g U [] []) y)
    (start_ : s.reg 2=.nil) (m : Marker w.heap dir loc U.dropLast.getLast?) :
    ∃t,(Rebound.search d).Runs s t (1500+500*arc.length) s.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? := by
  rcases signal_ with mixed|single
  · rcases start_signal seed chain high mixed with on|last_
    · obtain ⟨t,go,rest⟩ :=
        Rebound.accepted (skipped:=[]) seed.site st heap blank arg start_ seed.barrier m on
      exact ⟨t,go.mono (by simp [Rebound.work]) le_rfl,rest⟩
    · obtain ⟨t,go,rest⟩ :=
        Rebound.cheap walk st heap blank arg start_ seed.barrier m last_
      exact ⟨t,go.mono (by simp [Rebound.work];omega) le_rfl,rest⟩
  · obtain ⟨t,go,rest⟩ :=
      Rebound.sweep_runs (d:=d) walk st heap blank arg start_ seed.barrier m
    have cap := pure_short seed chain single walk
    exact ⟨t,go.mono (by unfold Rebound.work;omega) le_rfl,rest⟩

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

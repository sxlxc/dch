module

public import DCH.Merger.Machine.ScanPivotNativeMarchCall
import Mathlib.Tactic

/-! Two source fingers delimit the predecessor search in a replacement interval. A finger is allowed to enter in the interior of its source, provided its prefix covers all remaining visible candidates. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def Live (edge : Option Point) (x : Point) := ∀w∈edge,w.1<x.1

def openLeft (edge : Option Point) (P : List Point) := ∃x,P.getLast?=some x ∧ Live edge x

def count (edge : Option Point) (P : List Point) :=
  (P.filter fun x => decide (Live edge x)).length

theorem count_add (ok : Live edge x) : count edge (P++[x])=count edge P+1 := by simp [count,ok]

structure Slice (J : Inputs) (left arc right : List Point) (d : Bool)
    (P Q : List Point) (y : Point) : Prop where
  ok : J.Legal
  dis : exclusive J
  cut : J.visible=left++arc++y::right
  own : ∃tail,J.side (!d)=Q++y::tail
  other : ∃tail,J.side d=P++tail
  covers : ∀z∈arc,z∈J.side d → z∈P

namespace Slice

variable (slice : Slice J left arc right d P Q y)
include slice

theorem visible : y∈J.visible := slice.cut ▸ List.mem_append_right _ List.mem_cons_self

theorem own_y : y∈J.side (!d) := by
  obtain ⟨_,cut⟩ := slice.own
  exact cut ▸ List.mem_append_right _ List.mem_cons_self

theorem candidates : ∀z∈P,z∈J.side d := by
  obtain ⟨_,cut⟩ := slice.other
  exact fun _ hz => cut ▸ List.mem_append_left _ hz

theorem increasing : P.Pairwise fun a b => a.1<b.1 := by
  have order := (BaseChain.of_canonical (slice.ok.side_canonical d)).increasing
  obtain ⟨_,cut⟩ := slice.other
  rw [cut] at order
  exact (List.pairwise_append.mp order).1

theorem toward (hz : z∈arc) : Live left.getLast? z := by
  have order := upperChain_increasing J.points
  change List.Pairwise _ J.visible at order
  rw [slice.cut] at order
  exact fun _ hx => (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.2
    _ (List.mem_of_mem_getLast? hx) _ hz

theorem own_before (hz : z∈arc) (mem : z∈J.side (!d)) : z∈Q := by
  have order := upperChain_increasing J.points
  change List.Pairwise _ J.visible at order
  rw [slice.cut] at order
  have lt : z.1<y.1 := (List.pairwise_append.mp order).2.2 _
    (List.mem_append_right _ hz) _ List.mem_cons_self
  obtain ⟨_,cut⟩ := slice.own
  have inc := (BaseChain.of_canonical (slice.ok.side_canonical (!d))).increasing
  rw [cut] at inc mem
  rcases List.mem_append.mp mem with prior|later
  · exact prior
  rcases List.mem_cons.mp later with eq|after
  · exact False.elim (lt.ne (congrArg Prod.fst eq))
  · exact False.elim (lt.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ after))

theorem before : Selected J y Q.getLast? := by
  unfold Selected
  rw [Tangent.same_side slice.dis slice.own_y]
  obtain ⟨_,cut⟩ := slice.own
  exact Publish.previous_of_cut ((slice.ok.side_canonical (!d)).symm.trans cut)

theorem single (closed : ¬openLeft left.getLast? P) : ∀z∈arc,z∈J.side (!d) := by
  intro z hz
  by_contra ne
  have mem : z∈J.visible := slice.cut ▸ List.mem_append_left _ (List.mem_append_right _ hz)
  obtain ⟨g,side⟩ := Retained.visible_owned _ mem
  have eq : g=d := by cases g <;> cases d <;> simp_all
  subst g
  have inside := slice.covers _ hz side
  apply closed
  have order := slice.increasing
  have live := slice.toward hz
  cases P using List.reverseRecOn with
  | nil => contradiction
  | append_singleton P x =>
    refine ⟨x,by simp,?_⟩
    rcases List.mem_append.mp inside with before|last
    · exact fun _ low => (live _ low).trans ((List.pairwise_append.mp order).2.2 _ before _ List.mem_cons_self)
    · exact List.mem_singleton.mp last ▸ live

end Slice

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

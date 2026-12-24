module

public import DCH.Merger.Machine.ScanPivotNativeMarchTurn
import Mathlib.Tactic

/-! A certificate for each physical comparison in the mixed search. Each nonterminal comparison either discards one hidden packet candidate or advances one visible predecessor from the right. Neither transition requires a predicted bridge endpoint. -/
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

namespace March
variable {x y q : Point} {P mid : List Point}

def Selected (J : Inputs) (y : Point) (prior : Option Point) :=
  Publish.Previous (upperVertices (J.side (chooseSide J y)).toFinset) y prior

def Move (x y : Point) (prior : Option Point) := ∃q,prior=some q ∧ Beats x q y

inductive Path (J : Inputs) (edge : Option Point) :
    List Point → Point → Option Point → ℕ → Prop
  | empty {y : Point} : Path J edge [] y edge 0
  | discard {P : List Point} {x y : Point} {out : Option Point} {k : ℕ}
      (mem : y∈J.visible) (bad : ¬Good edge P.getLast? x y)
      (tail : Path J edge P y out k) : Path J edge (P++[x]) y out (k+1)
  | advance {P : List Point} {x y q : Point} {out : Option Point} {k : ℕ}
      (mem : y∈J.visible) (check : Good edge P.getLast? x y)
      (prev : Selected J y (some q)) (wins : Beats x q y)
      (tail : Path J edge (P++[x]) q out k) : Path J edge (P++[x]) y out (k+1)
  | found {P : List Point} {x y : Point} {prior : Option Point}
      (mem : y∈J.visible) (check : Good edge P.getLast? x y)
      (prev : Selected J y prior) (lose : ¬ Move x y prior) :
      Path J edge (P++[x]) y (some x) 1

theorem keep (cut : J.visible=left++mid++arc++y::right)
    (src : ∀q∈P++[x],q∈J.side d) (ord : (P++[x]).Pairwise fun u v => u.1<v.1)
    (hit : x∈mid) : Good left.getLast? P.getLast? x y := by
  have inc := upperChain_increasing J.points
  change List.Pairwise _ J.visible at inc
  rw [cut] at inc
  have xy : x.1<y.1 := (List.pairwise_append.mp inc).2.2 x
    (List.mem_append_left _ (List.mem_append_right _ hit)) y List.mem_cons_self
  have seen : x∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit))
  have past : y∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  have turn_ a (ha : a∈J.points) (ax : a.1<x.1) :=
    turn (mem_upperChain.mp seen) ha (upperVertices_subset _ (mem_upperChain.mp past)) ax xy
  refine ⟨xy,?_,?_⟩
  · intro a ha
    have low : a.1<x.1 := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp inc).1).1).2.2
      _ (List.mem_of_mem_getLast? ha) _ hit
    have member : a∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_of_mem_getLast? ha)))
    exact ⟨low,turn_ a (upperVertices_subset _ (mem_upperChain.mp member)) low⟩
  · intro z hz
    have mem := List.mem_of_mem_getLast? hz
    exact turn_ z (Tangent.side_subset J d (List.mem_toFinset.mpr (src _ (List.mem_append_left _ mem))))
      ((List.pairwise_append.mp ord).2.2 _ mem _ List.mem_cons_self)

theorem terminal (ok : J.Legal) (cut : J.visible=left++mid++y::right) (sub : mid⊆P++[x])
    (src : ∀q∈P++[x],q∈J.side d) (ord : (P++[x]).Pairwise fun u v => u.1<v.1)
    (good : Good left.getLast? P.getLast? x y) : (left++mid).getLast?=some x := by
  have member := Tangent.side_subset J d (List.mem_toFinset.mpr (src x (by simp)))
  have adj := Publish.previous_of_cut cut
  by_cases empty : mid=[]
  · subst mid
    rw [List.append_nil] at adj
    cases eq : left.getLast? with
    | none =>
      rw [eq] at adj
      obtain ⟨⟨q,hq,lt⟩,_⟩ := (Overlay.closure_iff_roof.mp (subset_upperClosure _ member)).1
      exact False.elim (good.1.not_ge ((adj _ (mem_upperChain.mp hq)).trans lt))
    | some a =>
      rw [eq] at adj
      exact False.elim (line adj member (good.2.1 _ eq).2)
  · rw [List.getLast?_append_of_ne_nil _ empty] at adj ⊢
    cases eq : mid.getLast? with
    | none => exact False.elim (empty (List.getLast?_eq_none_iff.mp eq))
    | some a =>
      rw [eq] at adj
      rcases List.mem_append.mp (sub (List.mem_of_getLast? eq)) with earlier|last
      · exact False.elim (not_last ok adj src ord earlier good)
      · exact congrArg some (List.mem_singleton.mp last)

theorem selected {s : Memory} (state : Staged s J dir l r A B loc L) (seen : y∈J.visible) :
    ∃prior,Selected J y prior := by
  obtain ⟨src⟩ := PaperReplace.staged_source state seen
  exact ⟨_,src.geom⟩

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

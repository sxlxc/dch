module

public import DCH.Merger.Machine.ScanPivotNativeZigSlice
import Mathlib.Tactic

/-! Discarding a blocked candidate preserves the visible interval. Otherwise the actual predecessor lies at one of the two fingers. A switch exchanges the two source prefixes. -/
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

theorem Slice.skip (a : Slice J left arc right d (P++[x]) Q y)
    (bad : ¬Good left.getLast? P.getLast? x y) :
    Slice J left arc right d P Q y := by
  obtain ⟨tail,eq⟩ := a.other
  refine ⟨a.ok,a.dis,a.cut,a.own,⟨x::tail,by simpa using eq⟩,?_⟩
  intro z hz mem
  rcases List.mem_append.mp (a.covers z hz mem) with m|last
  · exact m
  · exact False.elim (bad (keep (mid:=arc) (arc:=[]) (by simpa using a.cut)
      a.candidates a.increasing (List.mem_singleton.mp last ▸ hz)))

theorem Slice.otherPrev (a : Slice J left arc right d (P++[x]) Q y) :
    ∃tail,J.side d=P++x::tail := by
  obtain ⟨tail,eq⟩ := a.other
  exact ⟨tail,by simpa using eq⟩

theorem Slice.exchange (a : Slice J left (arc++[x]) right d (P++[x]) Q y) :
    Slice J left arc (y::right) (!d) Q P x := by
  obtain ⟨tail,eq⟩ := a.own
  exact ⟨a.ok,a.dis,by simpa using a.cut,by simpa using a.otherPrev,⟨y::tail,eq⟩,
    fun z hz mem => a.own_before (List.mem_append_left _ hz) mem⟩

theorem Slice.take_own (a : Slice J left (arc++[q]) right d P (Q++[q]) y) :
    Slice J left arc (y::right) d P Q q := by
  obtain ⟨tail,eq⟩ := a.own
  exact ⟨a.ok,a.dis,by simpa using a.cut,⟨y::tail,by simpa using eq⟩,a.other,
    fun z hz mem => a.covers z (List.mem_append_left _ hz) mem⟩

theorem Slice.steer (a : Slice J left arc right d (P++[x]) Q y)
    (pass : Good left.getLast? P.getLast? x y) :
    (∃rest,arc=rest++[x] ∧ ¬ Move x y Q.getLast?) ∨
      ∃rest q front,arc=rest++[q] ∧ Q=front++[q] ∧ Beats x q y := by
  cases arc using List.reverseRecOn with
  | nil =>
    have empty : ([] : List Point)⊆P++[x] := by simp
    have eq := terminal a.ok a.cut empty a.candidates a.increasing pass
    rw [List.append_nil] at eq
    exact False.elim (lt_irrefl _ (pass.2.1 _ eq).1)
  | append_singleton arc q =>
    have suffix : J.visible=left++arc++[q]++y::right := by simpa using a.cut
    have adjacent : Adjacent (upperVertices J.points) q y := (prev_iff suffix).mp (by simp)
    have owned := a.candidates x (by simp)
    by_cases other : q∈J.side d
    · have eq : q=x := by
        rcases List.mem_append.mp (a.covers q (by simp) other) with old|last
        · exact False.elim (not_last a.ok adjacent a.candidates a.increasing old pass)
        · exact List.mem_singleton.mp last
      subst q
      refine .inl ⟨arc,rfl,?_⟩
      rintro ⟨r,prev,wins⟩
      have p := a.before
      rw [prev] at p
      exact stop adjacent (Tangent.side_subset _ _ (upperVertices_subset _ p.1)) wins
    · have mem : q∈J.visible := mem_upperChain.mpr adjacent.1
      obtain ⟨g,here⟩ := Retained.visible_owned _ mem
      have eq : g=(!d) := by cases g <;> cases d <;> simp_all
      subst g
      have pred := a.before
      unfold Selected at pred
      rw [Tangent.same_side a.dis a.own_y] at pred
      obtain ⟨front,eq⟩ := List.getLast?_eq_some_iff.mp (Tangent.advance suffix a.own_y here pred).2
      exact .inr ⟨arc,q,front,rfl,eq,winner adjacent
        (Tangent.side_subset J d (List.mem_toFinset.mpr owned)) (distinct a.dis owned here)⟩

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

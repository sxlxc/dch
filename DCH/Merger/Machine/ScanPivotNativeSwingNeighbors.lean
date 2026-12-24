module

public import DCH.Merger.Machine.ScanPivotNativeSwingTrace
import Mathlib.Tactic

/-! With no inserted points, at most the old edited predecessor can newly appear before the right guard. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open Trim

theorem one_edited (ok : I.Legal) (legal : LegalReplace I d p [])
    (cut : I.visible=left++p::y::right) (own : y∈I.side d)
    (part : Tie.Cut I d p [] U V)
    (vis : x∈I.report (I.replace d p [])) (here : x∈(I.replace d p []).side d) :
    U.getLast?=some x := by
  have near := slab_visible ok legal part vis here
  have ⟨vy,lt⟩ := Glide.advance_guard cut (show y∈(y::right).head? from rfl)
  have neq : y≠p := fun eq => lt.ne' (congrArg Prod.fst eq)
  rw [slab,List.append_nil,right_neighbor ok legal part cut (keep_side own neq)] at near
  rcases List.mem_append.mp near with h|h
  · exact Option.mem_toList.mp h
  · have eq : y=x := Option.some.inj (Option.mem_toList.mp h)
    exact False.elim (of_decide_eq_true (List.mem_filter.mp vis).2 (eq ▸ vy))

theorem side_or (vis : x∈J.visible) : x∈J.side d ∨ x∈J.side (!d) := by
  have m := upperVertices_subset _ (mem_upperChain.mp vis)
  rw [←side_union _ d] at m
  exact (Finset.mem_union.mp m).imp List.mem_toFinset.mp List.mem_toFinset.mp

theorem pure_control (ok : I.Legal) (legal : LegalReplace I d p [])
    (dis : exclusive (I.replace d p [])) (missing : p∉(I.replace d p []).points)
    (cut : I.visible=left++p::y::right) (own : y∈I.side d) :
    Control (I.replace d p []) d left y := by
  let J := I.replace d p []
  have after : J.visible=left++I.report J++y::right :=
    JoinDelete.chain_splice missing legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  generalize eq : I.report J=R at after
  cases R using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at after
    exact Or.inl (Glide.no_report after)
  | append_singleton P q =>
    have high : q∈I.report J := by simp [eq]
    have vis : q∈J.visible := (List.mem_filter.mp high).1
    have edge : Adjacent (upperVertices J.points) q y := (prev_iff after).mp (by simp)
    rcases side_or (d:=d) vis with same|other
    · have mixed : ∃b∈left.getLast?, b∈J.side (!d) := by
        by_contra no
        have local_ : ∀b∈left.getLast?, b∈I.side d := by
          intro b hb
          have bv : b∈I.visible := cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hb)
          refine (side_or bv).resolve_right (fun h => no ⟨_,hb,?_⟩)
          rw [show J=I.replace d p [] from rfl,Solo.other_after];exact h
        have clear : Glide.Clear I d p y := ⟨own,left,right,cut,local_⟩
        have opp := (Glide.source_report ok legal clear high).resolve_left (by simp)
        exact distinct dis same (by rw [Solo.other_after];exact opp) rfl
      refine Or.inr (Or.inr ⟨mixed,q,same,edge,?_⟩)
      have prev : J.visible=(left++P)++q::y::right := by simpa using after
      cases P using List.reverseRecOn with
      | nil =>
        obtain ⟨b,low,here⟩ := mixed
        exact ⟨b,here,(prev_iff prev).mp (by simpa using low)⟩
      | append_singleton R x =>
        have adj : Adjacent (upperVertices J.points) x q := (prev_iff prev).mp (by simp)
        rcases side_or (d:=d) (mem_upperChain.mpr adj.1) with mine|opp
        · obtain ⟨U,V,part⟩ := Tie.split ok legal (by simp)
          have first := one_edited ok legal cut own part high same
          have second := one_edited (x:=x) ok legal cut own part (by change x∈I.report J;simp [eq]) mine
          exact False.elim (adj.2.2.1.ne (congrArg Prod.fst (Option.some.inj (second.symm.trans first))))
        · exact ⟨x,opp,adj⟩
    · exact Or.inr (Or.inl ⟨q,other,edge⟩)

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

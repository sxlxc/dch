module

public import DCH.Merger.Machine.ScanPivotNativeMarchPath
import Mathlib.Tactic

/-! The mixed search reaches the true last inserted vertex even if hidden insertions remain beyond it. The comparison bound counts each hidden retreat and each advance of an opposing source independently. -/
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
variable {x y : Point} {P mid : List Point}

theorem distinct (dis : exclusive J) (own : x∈J.side d) (opp : y∈J.side (!d)) : x≠y := by
  rintro rfl
  cases d
  · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr own) (List.mem_toFinset.mpr opp)
  · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr opp) (List.mem_toFinset.mpr own)

theorem solve (state : Staged w J dir l r A B loc L) (dis : exclusive J)
    (cut : J.visible=left++mid++arc++y::right) (src : ∀q∈P,q∈J.side d)
    (ord : P.Pairwise fun u v => u.1<v.1) (sub : mid⊆P)
    (across : y∈J.side (!d)) (same : ∀q∈arc,q∈J.side (!d)) :
    ∃k≤P.length+arc.length,Path J left.getLast? P y (left++mid).getLast? k := by
  suffices result : ∀fuel,P.length+arc.length≤fuel →
      ∃k≤P.length+arc.length,Path J left.getLast? P y (left++mid).getLast? k from
    result _ le_rfl
  intro fuel
  induction fuel generalizing P arc y right with
  | zero =>
    intro cap
    have zero : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P
    have none_ : mid=[] := by simpa using sub
    subst mid
    rw [List.append_nil]
    exact ⟨0,by omega,.empty⟩
  | succ fuel ih =>
    intro cap
    have seen : y∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
    cases P using List.reverseRecOn with
    | nil =>
      have none_ : mid=[] := by simpa using sub
      subst mid
      rw [List.append_nil]
      exact ⟨0,by omega,.empty⟩
    | append_singleton P x =>
      simp only [List.length_append,List.length_singleton] at cap ⊢
      have hx := src x (by simp)
      by_cases good : Good left.getLast? P.getLast? x y
      · obtain ⟨prior,before⟩ := selected state seen
        cases arc using List.reverseRecOn with
        | nil =>
          have eq := terminal state.legal (by simpa using cut) sub src ord good
          have adj := (prev_iff (show J.visible=left++mid++y::right by simpa using cut)).mp eq
          rw [eq]
          refine ⟨1,by omega,.found seen good before ?_⟩
          rintro ⟨q,rfl,wins⟩
          exact stop adj (Tangent.side_subset _ _ (upperVertices_subset _ before.1)) wins
        | append_singleton arc q =>
          have end_ : J.visible=(left++mid)++arc++[q]++y::right := by simpa using cut
          have hq := same q (by simp)
          have old : Selected J y (some q) := by
            have prev := before
            unfold Selected at prev
            rw [Tangent.same_side dis across] at prev
            have eq := (Tangent.advance end_ across hq prev).2
            exact eq ▸ before
          have won := winner ((prev_iff end_).mp (by simp))
            (Tangent.side_subset J d (List.mem_toFinset.mpr hx)) (distinct dis hx hq)
          simp only [List.length_append,List.length_singleton] at cap ⊢
          obtain ⟨k,le,path⟩ := ih (P:=P++[x]) (arc:=arc) (right:=y::right) (y:=q)
            (by simpa using cut) src ord sub hq (fun _ h => same _ (List.mem_append_left _ h))
            (by simp only [List.length_append,List.length_singleton];omega)
          simp only [List.length_append,List.length_singleton] at le
          exact ⟨k+1,by omega,.advance seen good old won path⟩
      · have shrink : mid⊆P := by
          intro q hq
          rcases List.mem_append.mp (sub hq) with m|last
          · exact m
          · exact False.elim (good (keep cut src ord (List.mem_singleton.mp last ▸ hq)))
        obtain ⟨k,le,path⟩ := ih cut (fun _ h => src _ (List.mem_append_left _ h))
          (List.pairwise_append.mp ord).1 shrink across same (by omega)
        exact ⟨k+1,by omega,.discard seen good path⟩

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

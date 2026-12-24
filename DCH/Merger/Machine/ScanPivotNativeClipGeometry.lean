module

public import DCH.Merger.Machine.ScanPivotNativeSwitch
import Mathlib.Tactic

/-! Test the replacement vertices against the right guard. Strict slope improvement finds the last visible inserted vertex whenever only inserted vertices appear or the whole insertion precedes a new suffix. -/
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

namespace Clip
variable {b : Point} {mid : List Point} {edge : Option Point}

def selectPoint (b : Point) (edge : Option Point) (q : Point) : Option Point :=
  if q.1<b.1 then match edge with
    | none => some q
    | some a => if Tangent.test b q a then some q else edge
  else edge

theorem selected {q : Point} (hit : q∈L.foldl (selectPoint b) edge) : q∈edge ∨ q∈L := by
  induction L generalizing edge with
  | nil => exact .inl hit
  | cons c cs ih =>
    rw [List.foldl_cons] at hit
    rcases ih hit with member|tail
    · cases edge <;> simp [selectPoint] at member ⊢ <;> grind
    · exact .inr (List.mem_cons_of_mem _ tail)

theorem blocked (prev : Publish.Previous (upperVertices J.points) b edge) (belongs : ∀q∈L,q∈J.points) :
    L.foldl (selectPoint b) edge=edge := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    have mem := belongs _ List.mem_cons_self
    have no : selectPoint b edge q=edge := by
      cases edge with
      | none =>
        obtain ⟨⟨x,hx,lt⟩,_⟩ := (Overlay.closure_iff_roof.mp (subset_upperClosure _ mem)).1
        have fail := ((prev _ (mem_upperChain.mp hx)).trans lt).not_gt
        simp [selectPoint,fail]
      | some c =>
        have below := upperEdge_support prev q (subset_upperClosure _ mem)
        have weak : (q.2-c.2)*(b.1-c.1)≤(b.2-c.2)*(q.1-c.1) := by
          unfold edgeHeight edgeSlope at below
          rw [←sub_le_iff_le_add',div_mul_eq_mul_div] at below
          exact (le_div_iff₀ (sub_pos.mpr prev.2.2.1)).mp below
        have absent : ¬Tangent.test b q c := by
          rintro ⟨_,turn⟩
          unfold Scan.strictTurn at turn
          linarith
        simp [selectPoint,absent]
    rw [List.foldl_cons,no]
    exact ih fun _ h => belongs _ (List.mem_cons_of_mem _ h)

theorem winner {q : Point} (cut : J.visible=left++mid++[q]++arc++b::right)
    (members : ∀x∈L,x∈J.points) (order : ∀x∈L,x.1<q.1) :
    selectPoint b (L.foldl (selectPoint b) left.getLast?) q=some q := by
  have inc := upperChain_increasing J.points
  change List.Pairwise _ J.visible at inc
  rw [cut] at inc
  have low : q.1<b.1 := (List.pairwise_append.mp inc).2.2 q
    (List.mem_append_left _ (by simp)) b List.mem_cons_self
  have point : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_left _ (by simp))
  have end_ : b∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  cases key : L.foldl (selectPoint b) left.getLast? with
  | none => simp [selectPoint,low]
  | some c =>
    have old : c∈J.points ∧ c.1<q.1 := by
      rcases selected (q:=c) key with prior|new
      · have hc := List.mem_of_mem_getLast? prior
        have vis : c∈J.visible := cut ▸ List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))
        exact ⟨upperVertices_subset _ (mem_upperChain.mp vis),
          (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp inc).1).1).2.2 c
            (List.mem_append_left _ hc) q List.mem_cons_self⟩
      · exact ⟨members _ new,order _ new⟩
    have slope := upperVertex_slopes (mem_upperChain.mp point) old.1
      (upperVertices_subset _ (mem_upperChain.mp end_)) old.2 low
    have test : Tangent.test b q c :=
      ⟨old.2,(div_lt_div_iff₀ (sub_pos.mpr low) (sub_pos.mpr old.2)).mp slope⟩
    simp [selectPoint,low,test]

theorem last_visible (cut : J.visible=left++mid++arc++b::right)
    (shape : mid=L ∨ arc=[] ∧ mid⊆L)
    (members : ∀q∈L,q∈J.points) (order : L.Pairwise fun x y => x.1<y.1) :
    L.foldl (selectPoint b) left.getLast?=(left++mid).getLast? := by
  cases mid using List.reverseRecOn with
  | nil =>
    rcases shape with eq|⟨rfl,_⟩
    · rw [←eq,List.append_nil];rfl
    · simpa using blocked (Publish.previous_of_cut (show J.visible=(left++[])++b::right by simpa using cut)) members
  | append_singleton mid q =>
    have finish {xs ys : List Point} (eq : L=xs++q::ys) :
        L.foldl (selectPoint b) left.getLast?=ys.foldl (selectPoint b) (some q) := by
      rw [eq] at order ⊢
      have last := winner (left:=left) (mid:=mid) (q:=q) (arc:=arc) (right:=right) (J:=J)
        (b:=b) (L:=xs) (by simpa using cut)
        (fun x hx => members x (eq ▸ List.mem_append_left _ hx))
        (fun x hx => (List.pairwise_append.mp order).2.2 _ hx _ List.mem_cons_self)
      rw [List.foldl_append,List.foldl_cons,last]
    rcases shape with eq|⟨rfl,sub⟩
    · rw [finish (xs:=mid) (ys:=[]) eq.symm]
      simp
    · obtain ⟨xs,ys,eq⟩ := List.append_of_mem (sub (show q∈mid++[q] by simp))
      have pos := Publish.previous_of_cut (show J.visible=(left++(mid++[q]))++b::right by simpa using cut)
      rw [finish eq]
      simpa using blocked (L:=ys) pos (fun x hx => members _ (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)))

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

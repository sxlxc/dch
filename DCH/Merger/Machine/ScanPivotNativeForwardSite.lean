module

public import DCH.Merger.Machine.ScanPivotNativeForwardRound
import Mathlib.Tactic

/-! Describe the two contiguous runs and the remaining candidates independently of machine state. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

structure Site (J : Inputs) (d : Bool) (b : Point) (W Z C R : List Point) : Prop where
  old : b∈J.side (!d)
  initial : ∀q∈W,q∈J.side (!d)
  later : ∀q∈Z,q∈J.side d
  visible : ∃left right,J.visible=left++b::(W++Z++right) ∧ (Z=[] → right=[])
  source : ∃P,J.side d=P++(C++R)
  head_eq : R.head?=Z.head?

variable {Z C : List Point}

theorem Site.here (site : Site J d b W Z C R) : b∈J.visible := by
  obtain ⟨_,_,cut,_⟩ := site.visible
  exact cut ▸ List.mem_append_right _ List.mem_cons_self

theorem Site.reject (site : Site J d b W Z (x::C) R) :
    Site J d b W Z C R := by
  obtain ⟨P,cut⟩ := site.source
  exact { site with source := ⟨P++[x],by simpa using cut⟩ }

theorem Site.advance (site : Site J d b (y::W) Z C R) :
    Site J d y W Z C R := by
  obtain ⟨left,right,cut,stop⟩ := site.visible
  exact ⟨site.initial _ List.mem_cons_self,fun _ m => site.initial _ (List.mem_cons_of_mem _ m),
    site.later,⟨left++[b],right,by simpa using cut,stop⟩,site.source,site.head_eq⟩

theorem Site.next_edge (site : Site J d b [] (x::Z) C R) :
    Adjacent (upperVertices J.points) b x := by
  obtain ⟨left,right,cut,_⟩ := site.visible
  have arc : J.visible=(left++[b])++x::(Z++right) := by simpa using cut
  exact (prev_iff arc).mp (by simp)

theorem Site.follows (site : Site J d b (y::W) Z C R) (ok : J.Legal)
    (own : J.side (!d)=U++b::V) :
    V.head?=some y ∧ Adjacent (upperVertices J.points) b y := by
  obtain ⟨left,right,cut,_⟩ := site.visible
  have arc : J.visible=(left++[b])++y::(W++Z++right) := by simpa using cut
  have adj := (prev_iff arc).mp (show (left++[b]).getLast?=some b by simp)
  have hy := site.initial y List.mem_cons_self
  have edge_ := adjacent_persists adj (upperClosure_mono (Tangent.side_subset J (!d)))
    (List.mem_toFinset.mpr site.old) (List.mem_toFinset.mpr hy)
  have inc := (BaseChain.of_canonical (ok.side_canonical (!d))).increasing
  rw [own] at inc hy
  rcases List.mem_append.mp hy with earlier|after
  · exact False.elim (adj.2.2.1.asymm ((List.pairwise_append.mp inc).2.2 _ earlier _ List.mem_cons_self))
  rcases List.mem_cons.mp after with eq|later
  · exact False.elim (adj.2.2.1.ne' (congrArg Prod.fst eq))
  cases V with
  | nil => contradiction
  | cons v V =>
    rcases List.mem_cons.mp later with rfl|rest
    · exact ⟨rfl,adj⟩
    have high : v∈upperVertices (J.side (!d)).toFinset :=
      mem_upperChain.mp (by rw [←ok.side_canonical,own];simp)
    have ord := List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1
    exact False.elim (((List.pairwise_cons.mp ord.2).1 _ rest).not_ge
      (edge_.2.2.2 _ high (ord.1 _ List.mem_cons_self)))

theorem Site.failure (site : Site J d b [] Z (x::C) R) (ok : J.Legal)
    (cut : J.side d=P++x::(C++R)) :
    ¬Passes b x (C++R).head? := by
  cases Z with
  | nil =>
    obtain ⟨left,right,eq,stop⟩ := site.visible
    have last := (lastAt_iff (S:=J.points) (p:=b)).mp
      (by change J.visible.getLast?=_;simp [eq,stop rfl])
    have mem : x∈J.side d := cut ▸ List.mem_append_right _ List.mem_cons_self
    exact fun h => h.1.not_ge (last.2 x (Tangent.side_subset _ _ (List.mem_toFinset.mpr mem))).1
  | cons y Z =>
    have hit : R.head?=some y := site.head_eq
    exact fails ok site.next_edge cut (List.mem_append_right _ (List.mem_of_head? hit))

theorem Site.success (site : Site J d b W Z [] (x::R)) (ok : J.Legal)
    (cut : J.side d=P++x::R) :
    Passes b x R.head? := by
  obtain ⟨left,right,eq,_⟩ := site.visible
  have hit : x∈Z := List.mem_of_head? site.head_eq.symm
  have inc := upperChain_increasing J.points
  change List.Pairwise _ J.visible at inc
  rw [eq] at inc
  have mem : x∈W++Z++right := List.mem_append_left _ (List.mem_append_right _ hit)
  exact passes ok (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)) site.here
    ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ mem) cut

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

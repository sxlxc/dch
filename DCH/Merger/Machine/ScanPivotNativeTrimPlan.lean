module

public import DCH.Merger.Machine.ScanPivotNativeTrimStop
import Mathlib.Tactic

/-! Start the edited finger at its first right neighbor and the unchanged finger at its current upper end. The shortened trace bounds the edited work by exactly the two old neighbors and the insertion. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

variable {g : Bool}

def prefixOf (J : Inputs) (d g : Bool) (U L V : List Point) :=
  if d=g then bounded U L V else J.side g

structure Seeded (J : Inputs) (d : Bool) (U L V left arc right : List Point)
    (g : Bool) (Q : List Point) (y : Point) : Prop where
  site : Slice J left arc right g (prefixOf J d g U L V) Q y
  barrier : Stop J arc (prefixOf J d g U L V) Q U.dropLast.getLast?
  cap : ∀q∈prefixOf J d g U L V++Q,q∈J.side d → q∈bounded U L V

theorem seeded (ok : I.Legal) (legal : LegalReplace I d p L) (dis : exclusive target_)
    (cut : Tie.Cut I d p L U V) (before : I.visible=left++p::right)
    {rest : List Point} (now : (target_).visible=left++arc++y::rest)
    (sub : arc⊆fresh_) (endpoint : y∈fresh_++right.head?.toList) :
    ∃g Q,Seeded target_ d U L V left arc rest g Q y := by
  have vis : y∈(target_).visible := now ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨owner,here⟩ := Retained.visible_owned _ vis
  obtain ⟨Q,tail,own⟩ := List.append_of_mem here
  let g := !owner
  let P := prefixOf target_ d g U L V
  have opposite : (target_).side (!g)=Q++y::tail := by simpa [g] using own
  have other : ∃tail,(target_).side g=P++tail := by
    by_cases eq : d=g
    · exact ⟨V.tail,by rw [←eq,split_after cut];simp [P,prefixOf,eq.symm]⟩
    · exact ⟨[],by simp [P,prefixOf,eq]⟩
  have site : Slice target_ left arc rest g P Q y := by
    refine ⟨legal.result,dis,now,⟨_,opposite⟩,other,?_⟩
    intro z h m
    unfold P prefixOf
    split
    · rename_i eq
      exact slab_bound ok legal cut (sub h) (eq ▸ m)
    · exact m
  have split : (target_).side d=U.dropLast++slab U L V++V.tail := by rw [split_bounded,←split_after cut]
  have S : U.dropLast⊆P++Q ∧ ∀q∈P++Q,q∈(target_).side d → q∈bounded U L V := by
    by_cases same : d=g
    · have eq : P=bounded U L V := by simp [P,prefixOf,same]
      refine ⟨fun _ h => List.mem_append_left _ (by rw [eq,←split_bounded];exact List.mem_append_left _ h),?_⟩
      intro q h hit
      rcases List.mem_append.mp h with m|m
      · exact eq ▸ m
      · have in_ : q∈(target_).side (!g) := opposite ▸ List.mem_append_left _ m
        exact False.elim (distinct dis (same ▸ hit) in_ rfl)
    · have eq : d=owner := by unfold g at same;cases owner <;> cases d <;> simp_all
      have own' : (target_).side d=Q++y::tail := by rw [←eq] at own;exact own
      have mem : y∈(target_).side d := eq ▸ here
      have old := bound_y ok legal cut before endpoint mem
      obtain ⟨upper,lower⟩ := before_subset legal.result ⟨_,own'⟩ split old
      refine ⟨fun _ h => List.mem_append_right _ (lower h),?_⟩
      intro q h hit
      rcases List.mem_append.mp h with m|m
      · exact False.elim (same (unique_owner dis hit (site.candidates _ m)))
      · rw [←split_bounded]
        exact upper m
  refine ⟨g,Q,site,?_,S.2⟩
  intro z hz
  have mz := List.mem_of_mem_getLast? hz
  have input : z∈(target_).side d := split ▸ List.mem_append_left _ (List.mem_append_left _ mz)
  refine ⟨S.1 mz,?_⟩
  intro q h b bz bq
  have same := unique_owner dis bz input
  have member := slab_visible ok legal cut (sub h) (same ▸ bq)
  have inc := (BaseChain.of_canonical (legal.result.side_canonical d)).increasing
  rw [split] at inc
  exact (List.pairwise_append.mp (List.pairwise_append.mp inc).1).2.2 _ mz _ member

theorem cap (s : Seeded J d U L V left arc right g Q y)
    (walk : Trail J left arc right g (prefixOf J d g U L V) Q y skipped)
    (split : J.side d=bounded U L V++V.tail)
    (hit : x∈clip U.dropLast.getLast? skipped) (own : x∈J.side d) :
    x∈slab U L V := by
  have all_ : x∈skipped := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset hit
  have member := s.cap _ (walk.ledger.members all_) own
  rw [←split_bounded] at member split
  rcases List.mem_append.mp member with past|now
  · have inc := (BaseChain.of_canonical (s.site.ok.side_canonical d)).increasing
    rw [split] at inc
    obtain ⟨z,hz,ge⟩ := last_ge past (List.pairwise_append.mp (List.pairwise_append.mp inc).1).1
    have old : z∈J.side d := split ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? hz))
    exact False.elim (ge.not_gt (above walk s.barrier _ hit _ hz d old own))
  · exact now

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

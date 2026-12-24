module

public import DCH.Merger.Machine.ScanPivotNativeMemoPair
import Mathlib.Tactic

/-! A reciprocal certificate survives the splice and remains valid after editing either side. Enrollment replaces only the incident pairs. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f : Mate}

def spliced (f : Mate) (p : Point) (L : List Point) : Mate :=
  fun q => if q∈L then none else Memo.detach f p q

theorem fresh (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉L)
    (dis : exclusive target_) (hq : q∈I.points) : q∉L := by
  intro h
  obtain ⟨_,_,split⟩ := Tie.split ok legal gone
  rw [←side_union _ d] at hq
  rcases Finset.mem_union.mp hq with own|other
  · exact split.fresh _ h (List.mem_toFinset.mp own)
  · have op : q∈(target_).side (!d) := by rw [Solo.other_after];exact List.mem_toFinset.mp other
    exact distinct dis (Tie.inserted ok legal gone h) op rfl

theorem Law.after (old : Law I f) (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉L)
    (missing : p∉(target_).points) (dis : exclusive target_) :
    Law target_ (spliced f p L) := by
  have mid := old.detach (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  have take (q) (hq : q∈(target_).points) (a) (pair : a∈spliced f p L q) :
      q∈I.points ∧ a∈Memo.detach f p q := by
    unfold spliced at pair
    split at pair
    · contradiction
    rename_i ne
    exact ⟨was hq ne,pair⟩
  have off (q) (m : q∈I.points) (a) (ha : a∈Memo.detach f p q) : a≠p := by
    have back := (mid.close _ m _ ha).2
    rintro rfl
    simp [Memo.detach] at back
  constructor
  · intro q hq a pair
    obtain ⟨m,ha⟩ := take q hq a pair
    obtain ⟨in_,back⟩ := mid.close _ m _ ha
    exact ⟨retains_input in_ (off _ m _ ha),by simp [spliced,fresh ok legal gone dis in_,back]⟩
  · intro q hq a pair le
    obtain ⟨m,ha⟩ := take q hq a pair
    exact (mid.cap _ m _ ha le).keep legal (off _ m _ ha) (fun eq => missing (eq ▸ hq))

theorem Law.enroll (old : Law J f) (hx : x∈J.points) (hy : y∈J.points)
    (rel : Directed J x y) : Law J (Memo.enroll f x y) := by
  have mid := (old.detach hx).detach hy
  have cases_ (q : Point) (hq : q∈J.points) (a : Point) (pair : a∈Memo.enroll f x y q) :
      (q=x ∧ a=y) ∨ (q=y ∧ a=x) ∨ (a≠x ∧ a≠y ∧ a∈Memo.detach (Memo.detach f x) y q) := by
    unfold Memo.enroll at pair
    split at pair
    · exact .inl ⟨by assumption,(Option.some.inj pair).symm⟩
    split at pair
    · exact .inr (.inl ⟨by assumption,(Option.some.inj pair).symm⟩)
    have back := (mid.close _ hq _ pair).2
    refine .inr (.inr ⟨?_,?_,pair⟩)
    · rintro rfl;simp [Memo.detach] at back
    · rintro rfl;simp [Memo.detach] at back
  constructor
  · intro q hq a pair
    rcases cases_ q hq a pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨ne,off,b⟩
    · exact ⟨hy,by by_cases eq : a=q <;> simp [Memo.enroll,eq]⟩
    · exact ⟨hx,by simp [Memo.enroll]⟩
    · have keep := mid.close _ hq _ b
      exact ⟨keep.1,by simp [Memo.enroll,ne,off,keep.2]⟩
  · intro q hq a pair le
    rcases cases_ q hq a pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,b⟩
    · exact rel.eq le ▸ rel
    · exact rel
    · exact mid.cap _ hq _ b le

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

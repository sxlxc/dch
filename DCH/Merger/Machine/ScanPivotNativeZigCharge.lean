module

public import DCH.Merger.Machine.ScanPivotNativeZigCall
import Mathlib.Tactic

/-! A discarded source row is never charged twice in the same search. Every such row lies outside the report and strictly beyond the lower guard. The charge distinguishes hidden rows from the unchanged visible suffix. -/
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

theorem off_prefix {tail : List Point} (ok : J.Legal) (cut : J.side d=P++x::tail) : x∉P := by
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut] at inc
  exact fun h => lt_irrefl _ ((List.pairwise_append.mp inc).2.2 _ h _ List.mem_cons_self)

theorem Slice.off (site : Slice J left arc right d P Q y) : y∉P++Q := by
  obtain ⟨tail,cut⟩ := site.own
  intro hit
  rcases List.mem_append.mp hit with lhs|rhs
  · exact distinct site.dis (site.candidates _ lhs) site.own_y rfl
  · exact off_prefix site.ok cut rhs

theorem Slice.lower (site : Slice J left arc right d (P++[x]) Q y) : x∉P++Q := by
  obtain ⟨tail,cut⟩ := site.otherPrev
  obtain ⟨rest,eq⟩ := site.own
  intro hit
  rcases List.mem_append.mp hit with lhs|rhs
  · exact off_prefix site.ok cut lhs
  · exact distinct site.dis (site.candidates x (by simp))
      (show x∈J.side (!d) from eq ▸ List.mem_append_left _ rhs) rfl

theorem Slice.upper (site : Slice J left arc right d P (Q++[q]) y) : q∉P++Q := by
  obtain ⟨rest,eq⟩ := site.own
  have cut : J.side (!d)=Q++q::y::rest := by simpa using eq
  intro hit
  rcases List.mem_append.mp hit with lhs|rhs
  · exact distinct site.dis (site.candidates _ lhs)
      (show q∈J.side (!d) from cut ▸ List.mem_append_right _ List.mem_cons_self) rfl
  · exact off_prefix site.ok cut rhs

structure Ledger (left arc P Q skipped : List Point) : Prop where
  members : skipped⊆P++Q
  unique : skipped.Nodup
  low : ∀x∈skipped,Live left.getLast? x
  excluded : ∀x∈skipped,x∉arc

theorem Trail.ledger (walk : Trail J left arc right d P Q y skipped) :
    Ledger left arc P Q skipped := by
  induction walk with
  | stop => exact ⟨by simp,by simp,by simp,by simp⟩
  | @skip arc right d P Q x y bad site live reject next ih =>
    have off : x∉bad := fun m => site.lower (ih.members m)
    refine ⟨?_,List.nodup_cons.mpr ⟨off,ih.unique⟩,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · simp
      · have hit := ih.members m
        simp only [List.mem_append] at hit ⊢
        tauto
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact live
      · exact ih.low _ m
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact fun member => reject (keep (mid:=arc) (arc:=[]) (by simpa using site.cut)
          site.candidates site.increasing member)
      · exact ih.excluded _ m
  | @exchange arc right d P Q x y bad site live pass stable next ih =>
    refine ⟨?_,ih.unique,ih.low,?_⟩
    · intro z hz
      have hit := ih.members hz
      simp only [List.mem_append] at hit ⊢
      tauto
    · intro z hz hit
      rcases List.mem_append.mp hit with prior|last
      · exact ih.excluded z hz prior
      · have eq := List.mem_singleton.mp last
        exact next.site.off (ih.members (eq ▸ hz))
  | @advance arc right d P Q x q y bad site live pass wins next ih =>
    refine ⟨?_,ih.unique,ih.low,?_⟩
    · intro z hz
      have hit := ih.members hz
      simp only [List.mem_append] at hit ⊢
      tauto
    · intro z hz hit
      rcases List.mem_append.mp hit with prior|last
      · exact ih.excluded z hz prior
      · have eq := List.mem_singleton.mp last
        exact site.upper (ih.members (eq ▸ hz))

theorem before_hidden (live : Live left.getLast? x) (inc : left.Pairwise fun a b => a.1<b.1) : x∉left := by
  cases left using List.reverseRecOn with
  | nil => simp
  | append_singleton left y =>
    have gt := live y (by simp)
    intro hit
    rcases List.mem_append.mp hit with a|b
    · exact gt.not_gt ((List.pairwise_append.mp inc).2.2 _ a _ List.mem_cons_self)
    · exact gt.ne' (congrArg Prod.fst (List.mem_singleton.mp b))

theorem Trail.off_window (walk : Trail J left arc right d P Q y skipped) :
    ∀x∈skipped,x∈J.points ∧ (x∉J.visible ∨ x∈right) := by
  intro x hx
  have site := walk.site
  have book := walk.ledger
  constructor
  · rcases List.mem_append.mp (book.members hx) with lhs|rhs
    · exact site.member lhs
    · obtain ⟨_,cut⟩ := site.own
      exact Tangent.side_subset J (!d) (List.mem_toFinset.mpr (cut ▸ List.mem_append_left _ rhs))
  · by_cases old : x∈J.visible
    · have order := upperChain_increasing J.points
      change List.Pairwise _ J.visible at order
      rw [site.cut] at order old
      apply Or.inr
      rcases List.mem_append.mp old with prefix_|suffix
      · rcases List.mem_append.mp prefix_ with older|now
        · exact False.elim (before_hidden (book.low _ hx)
            (List.pairwise_append.mp (List.pairwise_append.mp order).1).1 older)
        · exact False.elim (book.excluded _ hx now)
      · exact (List.mem_cons.mp suffix).resolve_left fun eq => site.off (book.members (eq ▸ hx))
    · exact .inl old

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

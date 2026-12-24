module

public import DCH.Merger.Machine.ScanPivotNativeTurnBill
import Mathlib.Tactic

/-! When at most one edited-side point enters the report, the rebased walk sees at most one hidden opposing point. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

def Sparse (J : Inputs) (d : Bool) (arc : List Point) :=
  ∀u∈arc,u∈J.side d → ∀v∈arc,v∈J.side d → u=v

theorem Sparse.sub (h : Sparse J d arc) (sub : Q⊆arc) : Sparse J d Q :=
  fun _ m a _ n b => h _ (sub m) a _ (sub n) b

theorem upper_bound (site : Slice J left arc right g R P x)
    (owned : b∈J.side g) (low : left.getLast?=some b)
    (out : arc⊆J.side g) (head_ : Head J g x R)
    (h : z∈R) (live : Live left.getLast? z) : z∈arc ∨ z∈R.getLast? := by
  obtain ⟨a,at_,le⟩ := last_ge h site.increasing
  have top := List.mem_of_getLast? at_
  rcases le.eq_or_lt with tie|lt
  · exact Or.inr (by rw [upperVertex_x_injective (Region.member site.ok (head_.members h))
      (Region.member site.ok (head_.members top)) tie];exact at_)
  have cap := head_.cap
  rw [at_] at cap
  exact Or.inl (Region.close_ site.ok site.cut (fun _ e => Option.some.inj (low.symm.trans e) ▸ owned)
    out (head_.members h) live (head_.members top) cap lt)

theorem terminal (site : Slice J left (arc++[x]) right d (P++[x]) Q y)
    (owned : b∈J.side (!d)) (low : left.getLast?=some b)
    (walk : Glide.Climb J (!d) x b R j) (head_ : Head J (!d) x R)
    (next : Trail J left arc (y::right) (!d) R P x skipped)
    (one : Sparse J d (arc++[x])) :
    j≤(arc++[x]).length ∧ (due J d (clip barrier skipped)).length≤1 := by
  have out : arc⊆J.side (!d) := by
    intro z hz
    have lt := below site.exchange.cut hz
    have vis : z∈J.visible := site.exchange.cut ▸ List.mem_append_left _ (List.mem_append_right _ hz)
    exact (Swing.side_or vis).resolve_left (fun h => lt.ne (congrArg Prod.fst
      (one _ (List.mem_append_left _ hz) h _ (by simp) (site.candidates x (by simp)))))
  obtain ⟨_,W,⟨nd,part,live⟩,rfl⟩ := climbed site.exchange owned low walk
  have bound {z : Point} := upper_bound (z:=z) next.site owned low out head_
  have len : R.getLast?.toList.length≤1 := by cases R.getLast? <;> simp
  constructor
  · have sub : W⊆arc++R.getLast?.toList := fun _ h =>
      List.mem_append.mpr ((bound (part h) (live _ h)).imp_right Option.mem_toList.mpr)
    have size := List.Nodup.length_le_of_subset nd sub
    rw [List.length_append,List.length_singleton]
    rw [List.length_append] at size
    omega
  · have sub : due J d (clip barrier skipped)⊆R.getLast?.toList := by
      intro z hz
      have seen := (List.takeWhile_prefix _).subset (List.mem_filter.mp hz).1
      have inR := (List.mem_append.mp (next.ledger.members seen)).resolve_right
        (fun h => distinct site.dis (site.candidates _ (List.mem_append_left _ h))
          (of_decide_eq_true (List.mem_filter.mp hz).2) rfl)
      exact Option.mem_toList.mpr ((bound inR (next.ledger.low _ seen)).resolve_left
        (next.ledger.excluded _ seen))
    exact (List.Nodup.length_le_of_subset
      (((List.takeWhile_prefix _).sublist.nodup next.ledger.unique).filter _) sub).trans len

theorem Road.sparse (path : Road J left b arc right d P Q y j skipped)
    (owned : b∈J.side (!d)) (low : left.getLast?=some b)
    (one : Sparse J d arc) :
    j≤arc.length ∧ (due J d (clip barrier skipped)).length≤1 := by
  induction path with
  | stop => simp [due,clip]
  | @skip arc right d P Q x y j bad site live reject next ih =>
    obtain ⟨le,cap⟩ := ih owned one
    refine ⟨le,?_⟩
    by_cases eq : barrier=some x
    · simp [clip,eq,due]
    have off : x∉J.side (!d) := fun h => distinct site.dis (site.candidates _ (by simp)) h rfl
    simpa [due,clip,eq,off] using cap
  | exchange site _ _ _ walk head_ next => exact terminal site owned low walk head_ next one
  | advance site _ _ _ _ ih =>
    obtain ⟨le,cap⟩ := ih owned (one.sub (fun _ h => List.mem_append_left _ h))
    exact ⟨le.trans (by simp),cap⟩

theorem Road.limit (path : Road J left b arc right d P Q y j skipped)
    (owned : b∈J.side (!d)) (low : left.getLast?=some b) :
    j≤(J.side (!d)).length := by
  induction path with
  | stop => simp
  | skip _ _ _ _ ih => exact ih owned
  | exchange site _ _ _ walk head_ _ =>
    obtain ⟨_,_,⟨nd,part,_⟩,rfl⟩ := climbed site.exchange owned low walk
    exact List.Nodup.length_le_of_subset nd (fun _ h => head_.members (part h))
  | advance _ _ _ _ _ ih => exact ih owned

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

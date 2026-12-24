module

public import DCH.Merger.Machine.ScanPivotNativeAnchorPath
import Mathlib.Tactic

/-! A parked boundary on the other input can gain credit only for genuinely inserted rows. No scan or locator lookup is charged to that side. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b : Point} {o : Spot}

theorem splice_bounds :
    (splice p L P).length≤P.length+L.length ∧ (splice p L P)⊆P++L := by
  induction P with
  | nil => simp [splice]
  | cons q P ih =>
    by_cases eq : q=p
    · simp only [splice,eq,↓reduceIte,List.length_append,List.length_cons]
      refine ⟨by omega,?_⟩
      intro z m
      rcases List.mem_append.mp m with fresh|old
      · exact List.mem_append_right _ fresh
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ old)
    · simp only [splice,eq,↓reduceIte,List.length_cons]
      exact ⟨by omega,List.cons_subset_cons _ ih.2⟩

theorem other_cost :
    ((target_).side (!(!d))).length≤(I.side (!(!d))).length+L.length ∧
    (remaining target_ (!d) b).card≤(remaining I (!d) b).card+L.length := by
  have step : (target_).side d=splice p L (I.side d) := by cases d <;>rfl
  constructor
  · rw [Bool.not_not,step]
    exact splice_bounds.1
  · have part : remaining target_ (!d) b⊆remaining I (!d) b ∪ L.toFinset := by
      intro z hz
      obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hz
      rw [Bool.not_not,step] at mem
      rcases List.mem_append.mp (splice_bounds.2 (List.mem_toFinset.mp mem)) with old|fresh
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨by rw [Bool.not_not];exact List.mem_toFinset.mpr old,ge⟩)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr fresh)
    exact (Finset.card_le_card part).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (List.toFinset_card_le _) _))

def Parked (o : Spot) := ∀x,o≠.vertex x

theorem idle (other : Parked o) :
    potential target_ F (!d) o≤potential I f (!d) o+1240*L.length := by
  have bound := (other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=p)).1
  cases o with
  | start =>
    simp only [potential,saved,reduceCtorEq,↓reduceIte]
    omega
  | vertex x => exact False.elim (other x rfl)
  | done => simp [potential]
  | across b =>
    have extra := (other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=b)).2
    simp only [potential,saved,reduceCtorEq,↓reduceIte]
    omega

theorem all_ahead (ok : I.Legal) (all_ : ∀z∈I.side (!d),b.1≤z.1) :
    potential I f d (.across b)=potential I f d .start := by
  have eq : prefixLen (I.side (!d)) b=0 := by
    have empty : (I.side (!d)).filter (fun z => decide (z.1<b.1))=[] :=
      List.filter_eq_nil_iff.mpr (fun _ m => by simp [all_ _ m])
    simp [prefixLen,empty]
  have card := remaining_size (d:=d) (x:=b) ok
  rw [eq,Nat.add_zero] at card
  simp [potential,saved,card]

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

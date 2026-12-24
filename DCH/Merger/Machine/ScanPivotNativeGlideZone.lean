module

public import DCH.Merger.Machine.ScanPivotNativeGlideCross
import Mathlib.Tactic

/-! A surviving sibling prefix can be retired only once as the active guard moves to the right. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

theorem new_subset (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (le : x.1≤y.1) :
    FreshZone target_ d y⊆FreshZone I d x := by
  have eq := Solo.other_after I d p L
  intro z hz
  obtain ⟨m,off⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨by rw [←eq];exact m,?_⟩
  rintro ⟨a,own,vis,lo,hi⟩
  exact off ⟨a,eq ▸ own,legal.survivors vis (fun h => away (h ▸ own)),lo,hi.trans_le le⟩

theorem old_contains (cut : I.visible=left++p::y::right) (pos : x=p ∨ x=y)
    (away : p∉I.side (!d)) (m : z∈I.side (!d))
    (ahead : Live left.getLast? z) : z∈FreshZone I d x := by
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  obtain ⟨ord,back,_⟩ := List.pairwise_append.mp inc
  have py := (List.pairwise_cons.mp back).1 y List.mem_cons_self
  have le : x.1≤y.1 := by rcases pos with rfl|rfl <;> simp [py.le]
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_⟩
  rintro ⟨a,own,vis,lo,hi⟩
  rw [cut] at vis
  rcases List.mem_append.mp vis with before|after
  · obtain ⟨b,hb,ab⟩ := Trim.last_ge before ord
    exact (lo.trans ab).not_gt (ahead b hb)
  rcases List.mem_cons.mp after with rfl|rest
  · exact away own
  have lt := hi.trans_le le
  rcases List.mem_cons.mp rest with rfl|tail_
  · exact lt.false
  · exact lt.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp back).2).1 _ tail_)

theorem survey_zone (path : Memo.Survey J d U L V left arc (y::right) f F skipped)
    (warm : Memo.Active f y) (own : y∈J.side d) :
    ∃P,Head J (!d) y P ∧ skipped⊆P ∧ ∀z∈skipped,Live left.getLast? z := by
  cases path with
  | empty _ no => contradiction
  | @search window rest g Q z P cold_ bad F top _ _ seed plan walk =>
    have eq : y=z := Option.some.inj top
    subst z
    have side := Trim.unique_owner seed.site.dis seed.site.own_y own
    have opp : g=(!d) := by rw [←side];simp
    cases plan with
    | direct wrong => rw [wrong] at side;cases g <;> contradiction
    | @consult R cold_ F diff route =>
      rw [(route.cached warm).1,List.nil_append]
      have cap := route.head seed.site.visible
      refine ⟨R,opp ▸ cap,?_,?_⟩
      · intro b hb
        have seen := (List.takeWhile_prefix _).subset (List.mem_filter.mp hb).1
        have sibling := of_decide_eq_true (List.mem_filter.mp hb).2
        rcases List.mem_append.mp (walk.ledger.members seen) with h|h
        · unfold reduced at h;split at h
          · exact h
          · contradiction
        · obtain ⟨_,cut⟩ := seed.site.own
          have member : b∈J.side d := by rw [←side,cut];exact List.mem_append_left _ h
          exact False.elim (distinct seed.site.dis member sibling rfl)
      · exact fun _ h => walk.ledger.low _ ((List.takeWhile_prefix _).subset (List.mem_filter.mp h).1)

theorem bill (nd : skipped.Nodup) (own : skipped.toFinset⊆FreshZone I d x)
    (part : FreshZone J d y⊆FreshZone I d x)
    (tie : ∀a∈skipped, a∈FreshZone J d y → ∀b∈skipped,b∈FreshZone J d y → a=b) :
    skipped.length+(FreshZone J d y).card≤(FreshZone I d x).card+1 := by
  have small : (skipped.toFinset ∩ FreshZone J d y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨m,n⟩ := Finset.mem_inter.mp ha
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hb
    exact tie _ (List.mem_toFinset.mp m) n _ (List.mem_toFinset.mp u) v
  have inside := Finset.card_le_card (Finset.union_subset own part)
  have price := Finset.card_union_add_card_inter skipped.toFinset (FreshZone J d y)
  rw [List.toFinset_card_of_nodup nd] at price
  omega

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

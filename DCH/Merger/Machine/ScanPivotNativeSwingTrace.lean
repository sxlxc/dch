module

public import DCH.Merger.Machine.ScanPivotNativeSwingIncoming
import Mathlib.Tactic

/-! A hit rules out a cold scan. Both the forward and backward traces are distinct subsets of the same exposed interval. -/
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
variable {b : Point} {T cold_ : List Point}

structure Traced (J : Inputs) (d : Bool) (left : List Point) (y : Point)
    (W skipped : List Point) : Prop where
  spec : ∃R, R⊆J.side (!d) ∧ Visits left R W ∧ Visits left R skipped ∧
    (Control J d left y → Reached J d y R)

theorem Survey.traced (survey : Survey J d U L V left arc (y::right) f F j skipped)
    (split : J.side d=bounded U L V++V.tail)
    (warm : Memo.Active f y) (own : y∈J.side d) :
    F=f ∧ ∃W,Traced J d left y W skipped ∧ j=W.length := by
  have nd := (survey.bound split).1
  cases survey with
  | empty _ no => contradiction
  | @search window rest g Q z P T cold_ bad j F top _ _ seed choice shift walk =>
    have eq : y=z := Option.some.inj top
    subst z
    have same := unique_owner seed.site.dis seed.site.own_y own
    have opp : g=(!d) := by rw [←same];simp
    have old := (choice.chosen seed split).site
    have post := (shift.chosen choice seed split).site
    have keep := shift.reached choice seed split own
    obtain ⟨W,visit,cost⟩ := shift.visits old
    have known : cold_=[] ∧ F=f := by
      cases choice with
      | direct wrong => rw [wrong] at same;cases g <;> contradiction
      | consult _ route => exact route.cached warm
    have none_ := known.1
    subst cold_
    rw [List.nil_append] at nd ⊢
    refine ⟨known.2,W,⟨T,?_,visit,⟨nd,?_,?_⟩,keep⟩,cost⟩
    · exact fun _ h => opp ▸ post.candidates _ h
    · intro b hb
      have seen := (List.takeWhile_prefix _).subset (List.mem_filter.mp hb).1
      have sibling := of_decide_eq_true (List.mem_filter.mp hb).2
      rcases List.mem_append.mp (walk.ledger.members seen) with h|h
      · exact h
      · obtain ⟨_,cut⟩ := seed.site.own
        have member : b∈J.side d := by rw [←same,cut];exact List.mem_append_left _ h
        exact False.elim (distinct seed.site.dis member sibling rfl)
    · exact fun _ h => walk.ledger.low _ ((List.takeWhile_prefix _).subset (List.mem_filter.mp h).1)

theorem Survey.probes (survey : Survey J d U L V left arc right f F j skipped)
    (split : J.side d=bounded U L V++V.tail) : j≤(J.side (!d)).length := by
  cases survey with
  | empty => exact Nat.zero_le _
  | search _ _ _ seed path shift _ =>
    exact shift.limit (path.chosen seed split).site (shift.chosen path seed split).site

theorem Receipt.probes (path : Receipt I d p L f F j skipped) :
    j≤(I.side (!d)).length := by
  rcases path with ⟨_,_,rfl,_⟩|⟨_,U,V,left,right,cut,_,walk⟩
  · exact Nat.zero_le _
  · rw [←Solo.other_after I d p L]
    exact walk.probes (split_after cut)

theorem Traced.charge (trace : Traced target_ d left y T skipped)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d))
    (cut : I.visible=left++p::y::right) (pos : x=p ∨ x=y)
    (rule : Control target_ d left y) :
    T.length+(Glide.FreshZone target_ d y).card≤(Glide.FreshZone I d x).card+1 ∧
    skipped.length+(Glide.FreshZone target_ d y).card≤(Glide.FreshZone I d x).card+1 := by
  obtain ⟨R,mem,walk,bill,condition⟩ := trace.spec
  have py := (Glide.advance_guard cut (show y∈(y::right).head? from rfl)).2
  have le : x.1≤y.1 := by rcases pos with rfl|rfl <;> simp [py.le]
  have part := Glide.new_subset legal away le
  have charge (W : List Point) (visit : Visits left R W) :
      W.length+(Glide.FreshZone target_ d y).card≤(Glide.FreshZone I d x).card+1 := by
    refine Glide.bill visit.1 ?_ part ?_
    · intro z h
      have hz := List.mem_toFinset.mp h
      have own := mem (visit.2.1 hz)
      rw [Solo.other_after] at own
      exact Glide.old_contains cut pos away own (visit.2.2 _ hz)
    · intro a ha out b hb live
      rcases condition rule with empty|⟨q,S,lo,head_,bridge,sub⟩
      · rw [empty] at visit;exact False.elim (List.not_mem_nil (visit.2.1 ha))
      have near : Glide.FreshZone target_ d y⊆Glide.FreshZone target_ d q := by
        intro z m
        obtain ⟨own,no⟩ := Finset.mem_filter.mp m
        refine Finset.mem_filter.mpr ⟨own,?_⟩
        rintro ⟨a,aa,vis,ge,lt⟩
        exact no ⟨a,aa,vis,ge,lt.trans_le lo⟩
      exact Option.some.inj
        ((Glide.head_boundary legal.result head_ bridge (sub (visit.2.1 ha)) (near out)).symm.trans
          (Glide.head_boundary legal.result head_ bridge (sub (visit.2.1 hb)) (near live)))
  exact ⟨charge T walk,charge skipped bill⟩

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

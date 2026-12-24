module

public import DCH.Merger.Machine.ScanPivotNativeTrimPlan
import Mathlib.Tactic

/-! Partition charged visits by ownership. The packet and its two immediate neighbors cover all extra visits on the edited source, regardless of the number of switches. -/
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

variable {R : List Point}

inductive Survey (J : Inputs) (d : Bool) (U L V : List Point) (left R right : List Point) : List Point → Prop
  | empty (none_ : R=[]) (end_ : right=[]) : Survey J d U L V left R right []
  | search {arc rest : List Point} {g : Bool} {Q : List Point} {y : Point} {skipped : List Point}
      (far_ : far J right=some y) (part : R++right.head?.toList=arc++[y]) (sub : arc⊆R)
      (ready : Seeded J d U L V left arc rest g Q y)
      (walk : Trail J left arc rest g (prefixOf J d g U L V) Q y skipped) :
      Survey J d U L V left R right (clip U.dropLast.getLast? skipped)

theorem survey (ok : I.Legal) (legal : LegalReplace I d p L) (dis : exclusive target_)
    (cut : Tie.Cut I d p L U V) (before : I.visible=left++p::right)
    (now : (target_).visible=left++fresh_++right) :
    ∃skipped,Survey target_ d U L V left fresh_ right skipped := by
  cases right with
  | cons y ys =>
    obtain ⟨g,Q,init⟩ := seeded ok legal dis cut before now (List.Subset.refl _)
      (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_,path⟩ := trail init.site
    exact ⟨_,.search rfl rfl (List.Subset.refl _) init path⟩
  | nil =>
    generalize eq : fresh_=R at now ⊢
    cases R using List.reverseRecOn with
    | nil => exact ⟨_,.empty rfl rfl⟩
    | append_singleton arc y =>
      have sub : arc⊆fresh_ := fun _ h => eq ▸ List.mem_append_left _ h
      obtain ⟨g,Q,init⟩ := seeded (rest:=[]) (y:=y) ok legal dis cut before (by simpa using now) sub
        (by simp [eq])
      obtain ⟨_,path⟩ := trail init.site
      exact ⟨_,.search (by simp [far,now]) (by simp) (fun _ m => List.mem_append_left _ m) init path⟩

def due (J : Inputs) (d : Bool) (skipped : List Point) :=
  skipped.filter (fun x => decide (x∈J.side (!d)))

theorem Survey.unique (t : Survey J d U L V left R right skipped) : skipped.Nodup := by
  cases t with
  | empty => simp
  | search _ _ _ _ walk => exact (List.takeWhile_prefix _).sublist.nodup walk.ledger.unique

theorem Survey.opposing (t : Survey J d U L V left R right skipped) :
    ∀q∈due J d skipped,q∈J.side (!d) ∧ q∉R ∧ Live left.getLast? q := by
  cases t with
  | empty => simp [due]
  | @search arc rest g Q y bad _ part _ _ walk =>
    intro q hq
    obtain ⟨member,hit⟩ := List.mem_filter.mp hq
    have old : q∈bad := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset member
    refine ⟨of_decide_eq_true hit,?_,walk.ledger.low _ old⟩
    intro h
    have here : q∈arc++[y] := part ▸ List.mem_append_left _ h
    rcases List.mem_append.mp here with earlier|last
    · exact walk.ledger.excluded _ old earlier
    · exact walk.site.off (walk.ledger.members (List.mem_singleton.mp last ▸ old))

theorem Survey.paid (t : Survey J d U L V left R right skipped)
    (split : J.side d=bounded U L V++V.tail) :
    skipped.length≤2+L.length+(due J d skipped).length := by
  have nd := t.unique
  cases t with
  | empty => simp
  | @search arc rest g Q y bad far_ part sub seed walk =>
    let scanned := clip U.dropLast.getLast? bad
    have cover : scanned⊆slab U L V++due J d scanned := by
      intro x hx
      by_cases own : x∈J.side d
      · exact List.mem_append_left _ (cap seed walk split hx own)
      · have old : x∈bad := (List.takeWhile_prefix (fun z => decide (U.dropLast.getLast?≠some z))).subset hx
        have member := (walk.off_window x old).1
        rw [←side_union _ d] at member
        have opp := List.mem_toFinset.mp ((Finset.mem_union.mp member).resolve_left
          (fun h => own (List.mem_toFinset.mp h)))
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true opp⟩)
    have le := List.Nodup.length_le_of_subset nd cover
    rw [List.length_append] at le
    exact le.trans (Nat.add_le_add slab_size le_rfl)

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

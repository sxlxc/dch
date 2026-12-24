module

public import DCH.Merger.Machine.ScanPivotNativeTurnRun
import Mathlib.Tactic

/-! A single receipt includes the cold traversal, the initial descent, the new rebase and every skipped point. -/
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

variable {j₂ : ℕ}

theorem invoice (path : Route J f d U L V left arc right g Q y P cold_ F)
    (s : Seeded J d U L V left arc right g Q y) (shift : Swing.Plan J d g left P Q y T j)
    (split : J.side d=bounded U L V++V.tail)
    (walk : Trace J d left arc right g T Q y j₂ skipped) :
    let bill := cold_++due J d (clip U.dropLast.getLast? skipped)
    bill.Nodup ∧ bill⊆J.side (!d) ∧ bill.Disjoint (arc++[y]) := by
  let tail := due J d (clip U.dropLast.getLast? skipped)
  obtain ⟨nd,own,off,absent⟩ := path.cold s
  have inside : tail⊆skipped :=
    fun _ m => (List.takeWhile_prefix _).subset (List.mem_filter.mp m).1
  have nodup : tail.Nodup := ((List.takeWhile_prefix _).sublist.nodup walk.ledger.unique).filter _
  have part := (shift.site path s split).2.1
  have prior : tail⊆P++Q := fun _ m =>
    List.mem_append.mpr ((List.mem_append.mp (walk.ledger.members (inside m))).imp_left (@part _))
  refine ⟨List.nodup_append.mpr ⟨nd,nodup,fun _ h _ m eq => off (eq ▸ h) (prior m)⟩,
    fun _ h => (List.mem_append.mp h).elim (@own _) (fun m => of_decide_eq_true (List.mem_filter.mp m).2),?_⟩
  intro x hx m
  rcases List.mem_append.mp hx with early|late
  · exact absent early m
  rcases List.mem_append.mp m with start_|stop_
  · exact walk.ledger.excluded _ (inside late) start_
  · exact walk.site.off (List.mem_singleton.mp stop_ ▸ walk.ledger.members (inside late))


inductive Survey (J : Inputs) (d : Bool) (U L V : List Point) (left R right : List Point) (f : Mate) : Mate → ℕ → List Point → Prop
  | empty (none_ : R=[]) (end_ : right=[]) : Survey J d U L V left R right f f 0 []
  | search {arc rest : List Point} {g : Bool} {Q : List Point} {y : Point} {P T cold_ skipped : List Point} {j j₂ : ℕ} {F : Mate}
      (far_ : far J right=some y) (part : R++right.head?.toList=arc++[y]) (sub : arc⊆R)
      (ready : Seeded J d U L V left arc rest g Q y)
      (path : Route J f d U L V left arc rest g Q y P cold_ F)
      (shift : Swing.Plan J d g left P Q y T j)
      (walk : Trace J d left arc rest g T Q y j₂ skipped) :
      Survey J d U L V left R right f F (j+j₂) (cold_++due J d (clip U.dropLast.getLast? skipped))

theorem survey (old : Law target_ f) (ok : I.Legal) (legal : LegalReplace I d p L) (dis : exclusive target_)
    (cut : Tie.Cut I d p L U V) (before : I.visible=left++p::right)
    (now : (target_).visible=left++fresh_++right) :
    ∃F j skipped,Survey target_ d U L V left fresh_ right f F j skipped := by
  cases right with
  | cons y ys =>
    obtain ⟨g,Q,init⟩ := seeded ok legal dis cut before now (List.Subset.refl _)
      (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_,_,_,open_⟩ := route old init
    obtain ⟨_,_,adjust_⟩ := Swing.plan open_ init (split_after cut)
    obtain ⟨_,_,path⟩ := trace (d:=d) (adjust_.chosen open_ init (split_after cut)).site
    exact ⟨_,_,_,.search rfl rfl (List.Subset.refl _) init open_ adjust_ path⟩
  | nil =>
    generalize eq : fresh_=R at now ⊢
    cases R using List.reverseRecOn with
    | nil => exact ⟨_,_,_,.empty rfl rfl⟩
    | append_singleton arc y =>
      have sub : arc⊆fresh_ := fun _ h => eq ▸ List.mem_append_left _ h
      obtain ⟨g,Q,init⟩ := seeded (rest:=[]) (y:=y) ok legal dis cut before (by simpa using now) sub
        (by simp [eq])
      obtain ⟨_,_,_,open_⟩ := route old init
      obtain ⟨_,_,adjust_⟩ := Swing.plan open_ init (split_after cut)
      obtain ⟨_,_,path⟩ := trace (d:=d) (adjust_.chosen open_ init (split_after cut)).site
      exact ⟨_,_,_,.search (by simp [far,now]) (by simp) (fun _ m => List.mem_append_left _ m) init open_ adjust_ path⟩

theorem Survey.law (t : Survey J d U L V left R right f F j skipped) (old : Law J f) : Law J F := by
  cases t with
  | empty => exact old
  | search _ _ _ s path _ _ => exact path.next s old

theorem Survey.bound (t : Survey J d U L V left R right f F j skipped)
    (split : J.side d=bounded U L V++V.tail) :
    skipped.Nodup ∧ skipped⊆J.side (!d) ∧ skipped.Disjoint R := by
  cases t with
  | empty => simp
  | search _ part _ s path shift walk =>
    obtain ⟨nd,own,off⟩ := invoice path s shift split walk
    refine ⟨nd,own,?_⟩
    rw [←part] at off
    exact fun _ h m => off h (List.mem_append_left _ m)



end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

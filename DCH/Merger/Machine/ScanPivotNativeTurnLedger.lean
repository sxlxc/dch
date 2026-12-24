module

public import DCH.Merger.Machine.ScanPivotNativeTurnRoad
import Mathlib.Tactic

/-! The shortened finger is a subprefix of the original finger and keeps the edit fence intact. -/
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
theorem Road.ledger (walk : Road J left b arc right d P Q y j skipped) :
    Ledger left arc P Q skipped := by
  induction walk with
  | stop => exact ⟨by simp,by simp,by simp,by simp⟩
  | @skip arc right d P Q x y j bad site live reject next ih =>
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
  | @exchange arc right d P Q x y j bad site live pass stable R path head_ next =>
    have ih := next.ledger
    refine ⟨?_,ih.unique,ih.low,?_⟩
    · intro z hz
      have hit := (List.mem_append.mp (ih.members hz)).imp_left (fun h => short site head_ h)
      simp only [List.mem_append]; tauto
    · intro z hz hit
      rcases List.mem_append.mp hit with prior|last
      · exact ih.excluded z hz prior
      · have eq := List.mem_singleton.mp last
        exact next.site.off (ih.members (eq ▸ hz))
  | @advance arc right d P Q x q y j bad site live pass wins next ih =>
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


theorem swapped (side : ∀z∈barrier,z∈J.side d)
    (fence : Stop J (arc++[x]) (P++[x]) Q barrier)
    (site : Slice J left (arc++[x]) right d (P++[x]) Q y) :
    Stop J arc R P barrier := by
  intro z hz
  obtain ⟨m,ord⟩ := fence.exchange site z hz
  refine ⟨List.mem_append_right _ ((List.mem_append.mp m).resolve_left ?_),ord⟩
  intro own
  obtain ⟨_,cut⟩ := site.own
  exact distinct site.dis (side z hz) (cut ▸ List.mem_append_left _ own) rfl

theorem Road.above (walk : Road J left b arc right d P Q y j skipped) (fence : Stop J arc P Q barrier)
    (side : ∀z∈barrier,z∈J.side d) :
    ∀x∈clip barrier skipped,∀z∈barrier,∀g,z∈J.side g → x∈J.side g → z.1<x.1 := by
  induction walk with
  | stop => simp [clip]
  | @skip arc right d P Q x y j bad site live reject next ih =>
    by_cases eq : barrier=some x
    · simp [clip,eq]
    intro t ht
    have mem : t∈x::clip barrier bad := by simpa [clip,eq] using ht
    rcases List.mem_cons.mp mem with rfl|later
    · intro z hz g owner here
      have gd := unique_owner site.dis here (site.candidates t (by simp))
      exact fence.lower site eq hz (gd ▸ owner)
    · exact ih (fence.skip eq) side _ later
  | exchange site _ _ _ _ _ next => exact Trim.above next (swapped side fence site)
  | advance site _ _ _ _ ih => exact ih (fence.advance site) side


end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

module

public import DCH.Merger.Machine.ScanPivotNativeMemoCall
import Mathlib.Tactic

/-! When the chord between the two surviving public guards hides every unchanged point, the retained contact proves this in constant time. All subsequent turns use the edited chain only. -/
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

variable {f F : Mate} {cold_ : List Point}

def Covered (H left : List Point) (y : Point) :=
  ∀x∈H,x.1<y.1 → ∃a∈left.getLast?, ¬Tangent.test y x a

theorem Covered.empty (h : Covered (J.side g) left y) (site : Head J g y P) :
    reduced left.getLast? y P=[] := by
  unfold reduced
  split
  · rename_i pass
    by_contra ne
    obtain ⟨x,last⟩ := Option.ne_none_iff_exists'.mp (by simpa using ne : P.getLast?≠none)
    have cap := site.cap
    rw [last] at cap
    obtain ⟨a,ha,bad⟩ := h x (site.members (List.mem_of_getLast? last)) cap.1
    exact bad (pass x last a ha)
  · rfl

theorem Route.protected (path : Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (old : Law J f) (owned_ : y∈J.side d) :
    Active F y ∧ (Active f y → cold_=[]) ∧ (Covered (J.side (!d)) left y → P=[]) := by
  have same := unique_owner seed.site.dis seed.site.own_y owned_
  have opp : g=(!d) := by rw [←same];simp
  cases path with
  | direct wrong => exact False.elim (by rw [wrong] at same;cases g <;> contradiction)
  | consult _ route =>
    exact ⟨(route.next old seed.site.visible seed.site.own_y).2.active seed.site.own_y,
      fun m => (route.cached m).1,
      fun c => Covered.empty (g:=g) (opp ▸ c) (route.head seed.site.visible)⟩

theorem Survey.protected (t : Survey J d U L V left R (y::right) f F skipped)
    (old : Law J f) (own : y∈J.side d) :
    Active F y ∧ (Covered (J.side (!d)) left y → Active f y → skipped=[]) := by
  cases t with
  | empty _ no => contradiction
  | @search arc rest g Q z P cold_ bad F top _ _ seed path walk =>
    have eq : y=z := Option.some.inj top
    subst z
    obtain ⟨ready,paid,empty⟩ := path.protected seed old own
    refine ⟨ready,?_⟩
    intro cover hit
    have bare := empty cover
    subst P
    rw [paid hit,List.nil_append]
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have mem : q∈bad := (List.takeWhile_prefix _).subset hq
    have inQ : q∈Q := by simpa using walk.ledger.members mem
    obtain ⟨_,eq⟩ := seed.site.own
    have same := unique_owner seed.site.dis seed.site.own_y own
    have src : q∈J.side d := by rw [←same,eq];exact List.mem_append_left _ inQ
    exact fun m => distinct seed.site.dis src (of_decide_eq_true m) rfl

theorem active_after (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉L) (law : Law I f) (dis : exclusive target_) (away : p∉I.side (!d))
    (live : y∈I.side d) (stay : y≠p) (m : Active f y) : Active (spliced f p L) y := by
  obtain ⟨x,pair,le⟩ := m
  have hy := Tangent.side_subset I d (List.mem_toFinset.mpr live)
  have old := law.cap _ hy _ pair le
  have ne : x≠p := by
    intro same
    subst x
    obtain ⟨g,own,eq|m⟩ := old
    · exact stay eq.1.symm
    · have same := unique_owner dis (keep_side (L:=L) own stay) (keep_side (d:=d) live stay)
      have opp : g=(!d) := by rw [←same];simp
      exact away (opp ▸ m.1)
  have diff : f p≠some y := fun h =>
    ne (Option.some.inj ((show f y=some x from pair).symm.trans
      (law.close _ (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) _ h).2))
  refine ⟨x,?_,le⟩
  simpa [spliced,detach,fresh ok legal gone dis hy,stay,diff] using pair

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

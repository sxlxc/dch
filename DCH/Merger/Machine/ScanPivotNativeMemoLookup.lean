module

public import DCH.Merger.Machine.ScanPivotNativeMemoTest
import Mathlib.Tactic

/-! The receipt distinguishes a constant-time cache hit from a newly certified contact, recording all predecessor traversals and the new reciprocal map. -/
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

variable {f F : Mate}

inductive Lookup (J : Inputs) (f : Mate) (arc right : List Point) (g : Bool)
    (Q : List Point) (y : Point) : List Point → List Point → Mate → Prop
  | hit {P : List Point} (old : Hit J g y f P) : Lookup J f arc right g Q y P [] f
  | miss {P skipped : List Point} (absent : ¬Active f y)
      (walk : Retreat J arc right g Q y (J.side g) P skipped) :
      Lookup J f arc right g Q y P skipped (enroll f (target P y) y)

theorem lookup (old : Law J f) (site : Slice J left arc right g (J.side g) Q y) :
    ∃P skipped F,Lookup J f (left++arc) right g Q y P skipped F := by
  by_cases hit : Active f y
  · obtain ⟨_,ok⟩ := find old site hit
    exact ⟨_,_,_,.hit ok⟩
  · obtain ⟨_,_,path⟩ := Retreat.beginning site
    exact ⟨_,_,_,.miss hit path⟩

theorem Lookup.head (route : Lookup J f R right g Q y P skipped F)
    (vis : y∈J.visible) : Head J g y P := by
  cases route with
  | hit h => exact h.contact
  | miss _ path => exact path.complete vis

theorem Lookup.next (route : Lookup J f R right g Q y P skipped F) (old : Law J f)
    (vis : y∈J.visible) (own : y∈J.side (!g)) : Law J F ∧ Hit J g y F P := by
  have h := route.head vis
  cases route with
  | hit hit => exact ⟨old,hit⟩
  | miss _ path =>
    have hy := upperVertices_subset _ (mem_upperChain.mp vis)
    have hx : target P y∈J.points := by
      unfold target
      cases eq : P.getLast? with
      | none => exact hy
      | some x => exact Tangent.side_subset _ g (List.mem_toFinset.mpr (h.members (List.mem_of_getLast? eq)))
    exact ⟨old.enroll hx hy (h.directed own),⟨by unfold enroll;split;exact congrArg some (by assumption);simp,h⟩⟩

theorem Lookup.cached (route : Lookup J f R right g Q y P skipped F)
    (ready : Active f y) : skipped=[] ∧ F=f := by
  cases route with
  | hit => exact ⟨rfl,rfl⟩
  | miss ne => exact False.elim (ne ready)

def fetchMiss : Routine 10 9 := .seq 0 seek (remember.code 0)
def consult : Routine 10 9 := .seq 0 (probePair.code 0) (.branch (.equal 2 0) fetchMiss Tangent.halt)

structure Opened (s t : Local) (J : Inputs) (loc : Point → ℕ) (left P : List Point)
    (y : Point) (f : Mate) : Prop where
  kept : Stayed s t
  args : Zig.Args t loc left P y
  body : Writes s.heap t.heap J loc
  table : Table t.heap J loc f

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

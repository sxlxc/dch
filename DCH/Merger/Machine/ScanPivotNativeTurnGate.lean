module

public import DCH.Merger.Machine.ScanPivotNativeTurnSweep
import Mathlib.Tactic

/-! The pointer machine obtains both owner tags directly from the visible guard records. -/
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

def Enabled (J : Inputs) (d g : Bool) (left : List Point) :=
  d=g ∧ ∃b∈left.getLast?, b∈J.side (!d)

def enabled (d : Bool) : Small :=
  .branch (.equal 5 0) no
    (.seq (Swing.membership 1 (!d)) (.branch (.equal 2 0) (Swing.membership 5 (!d)) .skip))

theorem enabled_exec (d : Bool) (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right g P Q y) (arg : Zig.Args s loc left P y) :
    Tests (enabled d) s (Enabled J d g left) := by
  have absent : (Comparison.equal 5 0).target s=some (decide (left.getLast?=none)) := by
    rw [Comparison.target,arg.base,arg.zero]
    cases left.getLast? <;> simp [Publish.encode]
  refine check_if absent (fun h => (reject arg.cur).weaken (by simp [Enabled,h])) ?_
  intro live
  obtain ⟨b,low⟩ := Option.ne_none_iff_exists'.mp live
  have ptr : s.reg 5=.ptr (loc b) := by rw [arg.base,low];rfl
  obtain ⟨u,first,f,owns⟩ := Swing.membership_exec (!d) st heap site.visible arg.cur arg.zero arg.cur
  have zero := (f.preserved 0 (by decide)).trans arg.zero
  have check : (Comparison.equal 2 0).target u=some (decide (y∈J.side (!d))) := by
    simp [Comparison.target,zero,owns]
  refine Tests.after (check_if check ?_ ?_) first f
  · intro hit
    have eq : g=d := by simpa using unique_owner site.dis site.own_y hit
    refine (Swing.membership_exec (!d) st (f.heap.trans heap) (site.bound low)
      ((f.preserved 5 (by decide)).trans ptr) zero (f.right.trans arg.cur)).weaken ?_
    simp [Enabled,low,eq]
  · intro miss
    have diff : d≠g := fun h => miss (h ▸ site.own_y)
    exact ⟨u,rfl,Fixed.refl _,by simp [owns,Enabled,miss,diff]⟩

inductive Trace (J : Inputs) (d : Bool) (left arc right : List Point)
    (g : Bool) (P Q : List Point) (y : Point) : ℕ → List Point → Prop
  | straight {bad : List Point} (off : ¬Enabled J d g left)
      (walk : Trail J left arc right g P Q y bad) :
      Trace J d left arc right g P Q y 0 bad
  | turn {b : Point} {j : ℕ} {bad : List Point}
      (same : d=g) (owned : b∈J.side (!g)) (low : left.getLast?=some b)
      (path : Road J left b arc right g P Q y j bad) :
      Trace J d left arc right g P Q y j bad

theorem trace (site : Slice J left arc right g P Q y) :
    ∃j skipped,Trace J d left arc right g P Q y j skipped := by
  by_cases on : Enabled J d g left
  · obtain ⟨rfl,b,low,m⟩ := on
    obtain ⟨_,_,walk⟩ := road site m low
    exact ⟨_,_,.turn rfl m low walk⟩
  · obtain ⟨_,walk⟩ := trail site
    exact ⟨_,_,.straight on walk⟩

theorem Trace.site (walk : Trace J d left arc right g P Q y j skipped) :
    Slice J left arc right g P Q y := by
  cases walk with
  | straight _ h => exact h.site
  | turn _ _ _ h => exact h.site

theorem Trace.ledger (walk : Trace J d left arc right g P Q y j skipped) :
    Ledger left arc P Q skipped := by
  cases walk with
  | straight _ h => exact h.ledger
  | turn _ _ _ h => exact h.ledger

theorem Trace.paid (s : Chosen J d U L V left arc right g P Q y)
    (walk : Trace J d left arc right g P Q y j skipped)
    (split : J.side d=bounded U L V++V.tail) :
    let scanned := clip U.dropLast.getLast? skipped
    scanned.length≤2+L.length+(due J d scanned).length := by
  cases walk with
  | straight _ h => exact Memo.paid s h split
  | turn same _ _ h => subst g;exact h.paid s split

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

module

public import DCH.Merger.Machine.ScanPivotNativeZigSteer
import Mathlib.Tactic

/-! A finite predecessor walk for arbitrary alternation. The trace records every hidden or out-of-window candidate that is inspected and discarded. Its length charge separates these from the newly visible points. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

inductive Trail (J : Inputs) (left : List Point) :
    List Point → List Point → Bool → List Point → List Point → Point → List Point → Prop
  | stop {arc right : List Point} {d : Bool} {P Q : List Point} {y : Point}
      (site : Slice J left arc right d P Q y)
      (closed : ¬openLeft left.getLast? P) : Trail J left arc right d P Q y []
  | skip {arc right : List Point} {d : Bool} {P Q : List Point} {x y : Point} {bad : List Point}
      (site : Slice J left arc right d (P++[x]) Q y) (live : Live left.getLast? x)
      (reject : ¬Good left.getLast? P.getLast? x y)
      (next : Trail J left arc right d P Q y bad) :
      Trail J left arc right d (P++[x]) Q y (x::bad)
  | exchange {arc right : List Point} {d : Bool} {P Q : List Point} {x y : Point} {bad : List Point}
      (site : Slice J left (arc++[x]) right d (P++[x]) Q y) (live : Live left.getLast? x)
      (pass : Good left.getLast? P.getLast? x y) (stable : ¬ Move x y Q.getLast?)
      (next : Trail J left arc (y::right) (!d) Q P x bad) :
      Trail J left (arc++[x]) right d (P++[x]) Q y bad
  | advance {arc right : List Point} {d : Bool} {P Q : List Point} {x q y : Point} {bad : List Point}
      (site : Slice J left (arc++[q]) right d (P++[x]) (Q++[q]) y)
      (live : Live left.getLast? x) (pass : Good left.getLast? P.getLast? x y) (wins : Beats x q y)
      (next : Trail J left arc (y::right) d (P++[x]) Q q bad) :
      Trail J left (arc++[q]) right d (P++[x]) (Q++[q]) y bad

theorem trail (site : Slice J left arc right d P Q y) :
    ∃skipped,Trail J left arc right d P Q y skipped := by
  suffices ∀fuel,P.length+Q.length≤fuel → ∃skipped,Trail J left arc right d P Q y skipped
    from this _ le_rfl
  intro fuel
  induction fuel generalizing P Q y right arc d with
  | zero =>
    intro cap
    have eq : P=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],.stop site (by simp [openLeft,eq])⟩
  | succ fuel ih =>
    intro cap
    by_cases start_ : openLeft left.getLast? P
    · obtain ⟨x,last,live⟩ := start_
      obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp last
      subst P
      simp only [List.length_append,List.length_singleton] at cap
      by_cases good : Good left.getLast? xs.getLast? x y
      · rcases site.steer good with ⟨rest,rfl,stable⟩|⟨rest,q,front,rfl,rfl,wins⟩
        · obtain ⟨_,more⟩ := ih site.exchange (by omega)
          exact ⟨_,.exchange site live good stable more⟩
        · simp only [List.length_append,List.length_singleton] at cap
          obtain ⟨_,more⟩ := ih site.take_own (by simp only [List.length_append,List.length_singleton];omega)
          exact ⟨_,.advance site live good wins more⟩
      · obtain ⟨_,more⟩ := ih (site.skip good) (by omega)
        exact ⟨_,.skip site live good more⟩
    · exact ⟨[],.stop site start_⟩

theorem Trail.site (walk : Trail J left arc right d P Q y skipped) : Slice J left arc right d P Q y := by
  cases walk <;> assumption

theorem Trail.limit (walk : Trail J left arc right d P Q y skipped) :
    skipped.length+arc.length≤count left.getLast? P+count left.getLast? Q := by
  induction walk with
  | @stop arc right d P Q y site stop =>
    have part : arc⊆Q.filter (fun x => decide (Live left.getLast? x)) := fun _ hx =>
      List.mem_filter.mpr ⟨site.own_before hx (site.single stop _ hx),decide_eq_true (site.toward hx)⟩
    have nd : arc.Nodup := by
      have valid : J.visible.Nodup :=
        (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
      rw [site.cut] at valid
      exact (List.nodup_append'.mp (List.nodup_append'.mp valid).1).2.1
    have le := List.Nodup.length_le_of_subset nd part
    unfold count
    simp only [List.length_nil]
    omega
  | skip _ live _ _ ih =>
    rw [count_add live,List.length_cons]
    omega
  | exchange _ live _ _ _ ih =>
    rw [count_add live,List.length_append,List.length_singleton]
    omega
  | advance site _ _ _ _ ih =>
    rw [count_add (site.toward (List.mem_append_right _ List.mem_cons_self)),List.length_append,List.length_singleton]
    omega

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

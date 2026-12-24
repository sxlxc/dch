module

public import DCH.Merger.Machine.ScanPivotNativeTurnContact
import Mathlib.Tactic

/-! A search trace changes its starting finger once, at the first opposing transition. -/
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
inductive Road (J : Inputs) (left : List Point) (b : Point) :
    List Point → List Point → Bool → List Point → List Point → Point → ℕ → List Point → Prop
  | stop {arc right : List Point} {d : Bool} {P Q : List Point} {y : Point}
      (site : Slice J left arc right d P Q y)
      (closed : ¬openLeft left.getLast? P) : Road J left b arc right d P Q y 0 []
  | skip {arc right : List Point} {d : Bool} {P Q : List Point} {x y : Point} {j : ℕ} {bad : List Point}
      (site : Slice J left arc right d (P++[x]) Q y) (live : Live left.getLast? x)
      (reject : ¬Good left.getLast? P.getLast? x y)
      (next : Road J left b arc right d P Q y j bad) :
      Road J left b arc right d (P++[x]) Q y j (x::bad)
  | exchange {arc right : List Point} {d : Bool} {P Q : List Point} {x y : Point} {j : ℕ} {bad : List Point}
      (site : Slice J left (arc++[x]) right d (P++[x]) Q y) (live : Live left.getLast? x)
      (pass : Good left.getLast? P.getLast? x y) (stable : ¬ Move x y Q.getLast?)
      {R : List Point} (walk : Glide.Climb J (!d) x b R j)
      (head_ : Head J (!d) x R) (next : Trail J left arc (y::right) (!d) R P x bad) :
      Road J left b (arc++[x]) right d (P++[x]) Q y j bad
  | advance {arc right : List Point} {d : Bool} {P Q : List Point} {x q y : Point} {j : ℕ} {bad : List Point}
      (site : Slice J left (arc++[q]) right d (P++[x]) (Q++[q]) y)
      (live : Live left.getLast? x) (pass : Good left.getLast? P.getLast? x y) (wins : Beats x q y)
      (next : Road J left b arc (y::right) d (P++[x]) Q q j bad) :
      Road J left b (arc++[q]) right d (P++[x]) (Q++[q]) y j bad

theorem road (site : Slice J left arc right d P Q y)
    (owned : b∈J.side (!d)) (at_ : left.getLast?=some b) :
    ∃j skipped,Road J left b arc right d P Q y j skipped := by
  suffices ∀fuel,P.length+Q.length≤fuel → ∃j skipped,Road J left b arc right d P Q y j skipped
    from this _ le_rfl
  intro fuel
  induction fuel generalizing P Q y right arc d with
  | zero =>
    intro cap
    have eq : P=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0,[],.stop site (by simp [openLeft,eq])⟩
  | succ fuel ih =>
    intro cap
    by_cases start_ : openLeft left.getLast? P
    · obtain ⟨x,last,live⟩ := start_
      obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp last
      subst P
      simp only [List.length_append,List.length_singleton] at cap
      by_cases good : Good left.getLast? xs.getLast? x y
      · rcases site.steer good with ⟨rest,rfl,stable⟩|⟨rest,q,front,rfl,rfl,wins⟩
        · obtain ⟨_,_,cut⟩ := List.append_of_mem owned
          obtain ⟨_,_,path⟩ := Glide.climb (y:=x) cut
          have head_ := (climbed site.exchange owned at_ path).1
          obtain ⟨_,more⟩ := trail (rebase site.exchange head_)
          exact ⟨_,_,.exchange site live good stable path head_ more⟩
        · simp only [List.length_append,List.length_singleton] at cap
          obtain ⟨_,_,more⟩ := ih site.take_own owned (by simp only [List.length_append,List.length_singleton];omega)
          exact ⟨_,_,.advance site live good wins more⟩
      · obtain ⟨_,_,more⟩ := ih (site.skip good) owned (by omega)
        exact ⟨_,_,.skip site live good more⟩
    · exact ⟨0,[],.stop site start_⟩

theorem Road.site (walk : Road J left b arc right d P Q y j skipped) : Slice J left arc right d P Q y := by
  cases walk <;> assumption


end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

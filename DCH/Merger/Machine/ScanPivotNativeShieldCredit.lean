module

public import DCH.Merger.Machine.ScanPivotNativeShieldCall
import Mathlib.Tactic

/-! The retained guards continue to carry credit after a protected splice. If the edited point was itself the guard, only its bank is retired. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open Boundary
open Handoff (Matches)
open Rebound (potential charge Special)
variable {o c : Boundary.Position} {a₀ a₁ : Marks}

def retire (o : Boundary.Position) (p : Point) : Boundary.Position :=
  if Boundary.mark o=.vertex p then .regular (.across p) else o

def move (a : Marks) (d : Bool) (p : Point) : Marks :=
  fun g => if g=d then retire (a d) p else a g

theorem move_live (live : Boundary.Live a₀) : Boundary.Live (move a₀ d p) := by
  intro g
  by_cases eq : g=d
  · subst g
    unfold move retire
    simp only [↓reduceIte]
    split
    · intro h;cases h
    · exact live _
  · simpa only [move,eq,↓reduceIte] using live g

theorem active (ok : I.Legal) (off : exclusive I) (valid : Relay.Valid I wallet)
    (held : Matches wallet d (Boundary.mark o)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) :
    Matches (trim wallet d p) d (Boundary.mark (retire o p)) ∧
      Boundary.credit target_ F (trim wallet d p) d (retire o p)≤Boundary.credit I f wallet d o := by
  by_cases hit : Boundary.mark o=.vertex p
  · obtain ⟨x,hx⟩ := held.held p hit
    have next : trim wallet d p d=none := by simp [trim,hx]
    have cost := restart_cost (f:=f) ok off valid held
    have shift : Shift (Boundary.mark o) (.across p) := hit ▸ Shift.drop
    have saved_ := off_shift (f:=f) (d:=d) (wallet:=wallet) shift ok
    have parked : Parked (.across p) := fun _ e => by cases e
    rw [retire,ite_eq_left hit,Boundary.credit,parked_equal (f:=f) (wallet:=wallet) parked]
    exact ⟨next,saved_.trans cost⟩
  rw [retire,ite_eq_right hit]
  have main (u) (eq : Boundary.mark o=.vertex u) :
      ∃x,wallet d=some (u,x) ∧ trim wallet d p d=some (u,x) := by
    obtain ⟨x,hx⟩ := held.held u eq
    have ne : u≠p := fun e => hit (e ▸ eq)
    exact ⟨x,hx,by simp [trim,hx,ne]⟩
  have zone (u : Point) := Finset.card_le_card (Glide.new_subset (x:=u) legal away le_rfl)
  cases o with
  | regular r =>
    cases r with
    | done => simp [Matches,Boundary.mark,Boundary.credit,Handoff.reserve,Anchor.potential]
    | start | across =>
      have old : wallet d=none := held
      have nil_ : trim wallet d p d=none := by simp [trim,old]
      exact ⟨nil_,(parked_equal (fun _ e => by cases e)).le⟩
    | vertex u =>
      obtain ⟨x,old,new⟩ := main _ rfl
      refine ⟨⟨_,new⟩,?_⟩
      have eq := (revive_at (f:=F) new).trans (revive_at (f:=f) old).symm
      specialize zone u
      simp only [Boundary.credit,Handoff.reserve,Anchor.potential,Anchor.saved,Swing.Both.potential,
        Glide.credit,rank,prior,reduceCtorEq,↓reduceIte,eq,Solo.other_after]
      omega
  | saved u =>
    obtain ⟨x,_,new⟩ := main _ rfl
    refine ⟨⟨_,new⟩,?_⟩
    specialize zone u
    simp only [Boundary.credit,stock,Solo.other_after]
    omega

theorem idle (ok : I.Legal) (valid : Relay.Valid I wallet)
    (held : Matches wallet (!d) (Boundary.mark c)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (next : Glide.Next I d p y) :
    Matches (trim wallet d p) (!d) (Boundary.mark c) ∧
      Boundary.credit target_ F (trim wallet d p) (!d) c≤
        Boundary.credit I f wallet (!d) c+450+1420*L.length := by
  refine ⟨held.same other,?_⟩
  cases c with
  | regular r =>
    refine Handoff.hold id ?_
    by_cases parked : Parked r
    · have cost := Anchor.idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=revive f wallet (!d))
        (F:=revive F (trim wallet d p) (!d)) parked
      omega
    unfold Parked at parked
    push Not at parked
    obtain ⟨u,rfl⟩ := parked
    obtain ⟨x,link⟩ := held.held u rfl
    have eq := (revive_at (f:=F) ((other (p:=p)).trans link)).trans (revive_at (f:=f) link).symm
    have rank_ := Dual.marked ok legal (fun _ _ => eq)
    have zone := Relay.available legal away dis (valid _ _ _ link).1 next
    have length_ := (other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
    simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit,
      Bool.not_not] at length_ ⊢
    omega
  | saved u =>
    obtain ⟨x,link⟩ := held.held u rfl
    have zone := Relay.available legal away dis (valid _ _ _ link).1 next
    have length_ := (other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
    simp only [Boundary.credit,stock]
    omega

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

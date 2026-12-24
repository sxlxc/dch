module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryDepart
import Mathlib.Tactic

/-! Pay both sides together, including switches in which the new right guard precedes the former one. -/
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

namespace Zig.Boundary
open March Memo Trim Glide Region Anchor Relay Handoff
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {o c o' c' : Position} {a₀ a₁ : Marks}

variable {v' : Spot}

structure Bill (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) (o c o' c' : Position) : Prop where
  here : Matches new_ d (mark o')
  there : Matches new_ (!d) (mark c')
  spent : 180*k+150*j+320*skipped.length+credit (I.replace d p L) F new_ d o'≤
    credit I f wallet d o+1310
  retained : credit (I.replace d p L) F new_ (!d) c'≤credit I f wallet (!d) c+450+1420*L.length

theorem transfer (rc : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=(left++[u])++p::y::right) (low : u∈I.side d) (high : y∈I.side (!d))
    (active : Matches wallet d (mark o)) (idle : Matches wallet (!d) (mark c))
    (from_ : Depart I d p L (left++[u]) y o v') (pass : Return I d p y c) :
    Bill I d p L f wallet F new_ k j skipped o c (.regular v') (.saved y) := by
  have h : Exit I d p u y := ⟨low,high,_,_,by simpa using cut⟩
  have off := was_exclusive away dis
  obtain ⟨step,R,a,walk,rfl⟩ := rc.exit_of off h
  have none_ : renew empty (!d) y (target R y) d=none := by simp [renew,empty]
  obtain ⟨match_,fee⟩ := leave step ready old valid legal away dis cut high active none_ from_
  exact ⟨match_,⟨target R y,by simp [renew]⟩,fee,install h ready.legal off legal valid idle pass⟩

theorem convert {g' : Spot} (bill : Handoff.Invoice I d p L f wallet F new_ k j skipped
    (mark o) (mark c) v' g') (ok : I.Legal) (off : exclusive I)
    (valid : Relay.Valid I wallet) (active : Matches wallet d (mark o))
    (idle : Matches wallet (!d) (mark c)) :
    Bill I d p L f wallet F new_ k j skipped o c (.regular v') (.regular g') := by
  obtain ⟨m,n,fee,cost⟩ := bill
  have a := restart_cost (f:=f) ok off valid active
  have b := restart_cost (f:=f) ok off valid idle
  exact ⟨m,n,by rw [credit];omega,by rw [credit];omega⟩

theorem ordinary (rc : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (active : Matches wallet d (mark o)) (idle : Matches wallet (!d) (mark c))
    (pass : Enter I d left y (mark o)) :
    Bill I d p L f wallet F new_ k j skipped o c (.regular (.vertex y)) c := by
  have bill := Handoff.ordinary rc ready old valid legal away dis cut h active idle pass
  have base := convert bill ready.legal (was_exclusive away dis) valid active idle
  refine ⟨bill.here,bill.there,base.spent,?_⟩
  cases c with
  | regular => exact base.retained
  | saved b =>
    obtain ⟨x,hit⟩ := idle.held b rfl
    have fee := Relay.available legal away dis (valid _ _ _ hit).1 (show Next I d p y from ⟨h.1,_,_,cut⟩)
    have len := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=b)).1
    simp only [credit,stock]
    omega

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

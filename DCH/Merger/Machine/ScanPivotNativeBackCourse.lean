module

public import DCH.Merger.Machine.ScanPivotNativeBackLocal
import Mathlib.Tactic

/-! Permit all packets at a first contact and combine arbitrary interior edits, including short opposing chains, with both directed sweeps. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open History
variable {before after : History.State} {jobs : List Request} {time peak k : ℕ}
  {mode : Directions} {e : Request}

theorem Receipt.follow (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (next : Next I d p y) : guards new_=shift (guards wallet) d y := by
  funext g
  by_cases side : g=d
  · subst g
    obtain ⟨hi,left,right,cut⟩ := next
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_,saved,_,_⟩ := receipt
    obtain ⟨rfl,rfl⟩ := same_position cut eq
    cases saved with
    | end_ no => exact False.elim (no ⟨_,rfl,hi⟩)
    | @next z x at_ own hit le =>
      obtain rfl : y=z := Option.some.inj at_
      simp [guards,shift,renew]
  · have eq : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    rw [shift,ite_eq_right (fun h => False.elim (side h)),eq]
    simp [guards,receipt.other next]

theorem initial (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped)
    (next : Next before.input e.side e.point y) (cold_ : guards wallet e.side=none) :
    clock e before.input k j skipped+potential after.input new_ mode≤
      potential before.input wallet mode+4655*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have idle := call.receipt.passive (g:=mode (!e.side)) ready.legal call.ready call.eligible.edit
    call.eligible.away call.eligible.exclusive next
  have saved : guards new_ e.side=some y := by rw [call.receipt.follow next];simp [shift]
  have active : work (e.next before.input) new_ e.side (mode e.side)≤
      650*(before.input.side (!e.side)).length := by
    unfold work
    rw [saved,Request.next,←Solo.other_after before.input e.side e.point e.packet]
    exact reserve_cap
  have credit : work before.input wallet e.side (mode e.side)=
      1450*(before.input.side (!e.side)).length := by rw [work,cold_]
  obtain ⟨backward,forward,nd,sub,_⟩ := call.bound
  have length_ := List.Nodup.length_le_of_subset nd sub
  rw [call.update,Back.split e.side,Back.split (I:=before.input) e.side,clock,Request.units,credit]
  simp only [Request.output,Request.next] at active ⊢
  omega

def Course (mode : Directions) : Guards → Inputs → List Request → Prop
  | _,_,[] => True
  | a,I,e::es => ∃y,Next I e.side e.point y ∧
      (a e.side=none ∨ LocalEdit I e.side e.point e.packet ∨ Travel mode a I e.side e.point e.packet y) ∧
      Course mode (shift a e.side y) (e.next I) es

theorem Journey.course {a : Guards} (path : Journey mode a I jobs) : Course mode a I jobs := by
  induction jobs generalizing I a with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨y,go,tail⟩ := path
    exact ⟨y,go.1,Or.inr (Or.inr go),ih tail⟩

theorem billed_course (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Course mode (guards wallet) before.input jobs) :
    time+potential after.input new_ mode≤potential before.input wallet mode+
      4655*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | @cons s u t e es a b i time peak b₁ b₂ a₁ a₂ xs ys f M F c w z head _ ih =>
    obtain ⟨y,next,pass,rest⟩ := path
    rw [←head.update,←head.receipt.follow next] at rest
    have later := ih rest
    rw [units,←head.update]
    rcases pass with cold_|interior|normal
    · have fee := initial (mode:=mode) head next cold_
      omega
    · have fee := local_bound (mode:=mode) head interior
      omega
    · have fee := (invoked head normal).2
      omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

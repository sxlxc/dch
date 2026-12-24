module

public import DCH.Merger.Machine.ScanPivotNativeShieldAccounting
import Mathlib.Tactic

/-! Arbitrary interleaving of supported edits and exposed maximum deletions. No guard motion or packet hypotheses are needed on protected intervals. -/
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

open History
open RimDelete (Maximum packetSize)
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {log_ : Trace}

def Fits (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet) :=
  Maximum I d p L ∨ Test I d p f wallet

def Covered : Inputs → List Request → Trace → Prop
  | _,[],[] => True
  | I,e::es,(f,w)::log_ => Fits I e.side e.point e.packet f w ∧ Covered (e.next I) es log_
  | _,_,_ => False

theorem free (h : Fits I d p L f wallet) (ok : I.Legal)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (rc : Receipt I d p L f wallet F new_ k j skipped) :
    k=0 ∧ j=0 ∧ charge (Special I d p L) skipped=0 := by
  rcases rc with ⟨_,_,_,rfl,rfl,rfl⟩|⟨no,step⟩
  · simp [charge]
  exact (h.resolve_right no).free ok legal away dis step

theorem fits_move (h : Fits I d p L f wallet) (ok : I.Legal) (legal : LegalReplace I d p L)
    (live : Boundary.Live a₀) : ∃a₁,Motion I d p L f wallet a₀ a₁ ∧ Boundary.Live a₁ := by
  by_cases test : Test I d p f wallet
  · exact ⟨_,by rw [Motion,ite_eq_left test],move_live live⟩
  simpa only [Motion,ite_eq_right test] using (h.resolve_right test).move ok legal live

theorem paid (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (path : Covered before.input jobs log_) :
    k=0 ∧ j=0 ∧ skipped=[] ∧
      time+415*packetSize jobs=5907*jobs.length+551*volume before.input jobs := by
  induction run with
  | nil => simp [packetSize,volume]
  | @cons s u t e es a b i time peak b₁ b₂ a₁ a₂ log_ xs ys f M F c w z head _ ih =>
    obtain ⟨high,rest⟩ := path
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    obtain ⟨rfl,rfl,fee⟩ := free high ready.legal head.eligible.edit head.eligible.away
      head.eligible.exclusive head.receipt
    obtain ⟨rfl,rfl,rfl,tail⟩ := ih (head.update ▸ rest)
    have no : Rebound.charged s.input e xs=[] :=
      List.length_eq_zero_iff.mp ((Rebound.charged_length ..).trans fee)
    rw [no,clock,fee,packetSize,volume,←head.update,Request.volume,List.length_cons]
    exact ⟨rfl,rfl,rfl,by omega⟩

theorem admissible (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (path : Covered before.input jobs log_) (live : Boundary.Live a₀) :
    ∃a₁,Through a₀ before.input jobs log_ a₁ ∧ Boundary.Live a₁ := by
  induction run generalizing a₀ with
  | nil => exact ⟨_,rfl,live⟩
  | cons head _ ih =>
    obtain ⟨high,rest⟩ := path
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    obtain ⟨mid,open_,next⟩ := fits_move high ready.legal head.eligible.edit live
    obtain ⟨final_,loop,stable⟩ := ih (head.update ▸ rest) next
    exact ⟨_,⟨mid,open_,head.update ▸ loop⟩,stable⟩

theorem local_bound (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (path : Covered before.input jobs log_) :
    time≤6458*RimDelete.count before.input+7145*packetSize jobs := by
  have charge_ := (paid run path).2.2.2
  obtain ⟨delta,sum⟩ := totals run
  have vis := RimDelete.visible_count after.input
  omega

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

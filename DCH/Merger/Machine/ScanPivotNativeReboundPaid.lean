module

public import DCH.Merger.Machine.ScanPivotNativeReboundCall
import Mathlib.Tactic

/-! One unconditional useful case pays directly, even when the old opposing interval is long and the deleted point reveals a same-side successor. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem Special.free (h : Special I d p L)
    (receipt : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    new_=empty ∧ k=0 ∧ j=0 := by
  obtain ⟨U,V,left,right,view,cut,_,⟨b,low,own⟩,y,high,member⟩ := h
  obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp high
  have old := was_exclusive away dis
  have no : ¬Handoff.Trigger I d left (y::R) := by
    rintro ⟨_,_,u,at_,active⟩
    exact distinct old active own (Option.some.inj (Eq.trans (Eq.symm at_) low))
  have diff : ¬Same I d (y::R) := by
    rintro ⟨z,pos,high⟩
    exact distinct old high member (Option.some.inj pos).symm
  obtain ⟨eq,rfl,step⟩ := Handoff.clear (receipt.regular_of old cut no) cut diff
  have path := (step.branch cut).resolve_right (fun h => distinct old h.2 member rfl)
  exact ⟨eq,rfl,(path.anchor.boundary away dis cut member).1⟩

theorem direct (e : Handoff.Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (signal_ : Special I d p L) :
    ∃F skipped t es loc e',Handoff.Receipt I d p L f wallet F empty 0 0 skipped ∧
      (merger d).Runs (Handoff.wide s start wallet e) (Handoff.wide t loc empty e')
        (5656+687*L.length+551*(fresh_).length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ empty ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨F,new_,k,j,skip,t,es,loc,e',path,go,rest⟩ :=
    runs e initial valid law tab arg root packet legal away dis private_
  obtain ⟨rfl,rfl,rfl⟩ := signal_.free path away dis
  exact ⟨F,skip,t,es,loc,e',path,by simpa only [charge,signal_,↓reduceIte,mul_zero,add_zero] using go,rest⟩

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

module

public import DCH.Merger.Machine.ScanPivotNativeBackBudget
import Mathlib.Tactic

/-! The bidirectional program uses a single actual cost and a reusable state invariant. The choice of accounting directions never affects the executed pointer code. -/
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

variable {k : ℕ} {mode : Directions}

theorem combined (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Travel mode (guards wallet) I d p L y) :
    guards new_=shift (guards wallet) d y ∧
      180*k+150*j+320*skipped.length+potential target_ new_ mode≤
        potential I wallet mode+1460+1450*L.length := by
  obtain ⟨id,direct⟩ := receipt.active ready old valid legal away dis pass
  have idle := receipt.passive (g:=mode (!d)) ready.legal valid legal away dis pass.1
  constructor
  · funext g
    by_cases side : g=d
    · simp [shift,side,id]
    have eq : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    rw [shift,ite_eq_right (fun h => False.elim (side h)),eq]
    simp [guards,receipt.other pass.1]
  · rw [Back.split d,Back.split (I:=I) d]
    omega

theorem billed (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (pass : Travel mode (guards wallet) I d p L y) :
    ∃F new_ k j skipped t es loc time,Receipt I d p L f wallet F new_ k j skipped ∧
      (algorithm d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_)
        time
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F ∧
      guards new_=shift (guards wallet) d y ∧
      time+potential target_ new_ mode≤potential I wallet mode+4506*(1+L.length+(fresh_).length) := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    runs initial valid law tab arg root packet legal away dis private_
  obtain ⟨held,fee⟩ := combined path ready law valid legal away dis pass
  exact ⟨F,new_,k,j,skipped,t,es,loc,_,path,go,⟨reg,ready⟩,res,out,next_,law',fields,held,by omega⟩

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

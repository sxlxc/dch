module

public import DCH.Merger.Machine.ScanPivotNativeDuoOuter
import Mathlib.Tactic

/-! One program supports arbitrary interleavings of the two input sides and both orderings of their maxima. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Permitted (I : Inputs) (g : Bool) (b u : Point) (d : Bool) (p : Point) (L : List Point) :=
  if d=g then Allowed I d b p L else u.1<p.1

def merger (g d : Bool) : Routine 14 9 := if d=g then Peel.merger d else outer d

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (tracked : Tracked I g b u wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (perm : Permitted I g b u d p L) :
    ∃F new_ v k t es loc,
      (merger g d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_)
        (4201+537*L.length+551*(fresh_).length+180*k)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧ Tracked target_ g b v new_ ∧
      180*k+stock target_ g v new_≤stock I g u wallet+180+180*L.length := by
  by_cases side : d=g
  · subst g
    rw [merger,ite_eq_left rfl]
    obtain ⟨F,new_,v,k,t,es,loc,run,at_,out,frame,law_,tab_,h,fee⟩ :=
      Peel.runs initial tracked law tab arg root packet legal away dis private_
        (by simpa [Permitted] using perm)
    exact ⟨F,new_,v,k,t,es,loc,run,at_,out,frame,law_,tab_,h,by omega⟩
  · rw [merger,ite_eq_right side]
    rw [Permitted,ite_eq_right side] at perm
    obtain rfl : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    obtain ⟨F,new_,t,es,loc,run,at_,out,frame,law_,tab_,h,fee⟩ :=
      outer_runs initial tracked law tab arg root packet legal away dis private_ perm
    exact ⟨F,new_,u,0,t,es,loc,run.mono (by omega) le_rfl,at_,out,frame,law_,tab_,h,by omega⟩

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

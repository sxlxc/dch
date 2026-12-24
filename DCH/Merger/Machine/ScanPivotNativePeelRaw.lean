module

public import DCH.Merger.Machine.ScanPivotNativePeelGeometry
import Mathlib.Tactic

/-! Use the ordinary 10-register replacement body when a maximum is removed, reserving the renewed contacts in a separate bank. -/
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

namespace Zig.Peel
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem cheap (path : Swing.Receipt I d p L f F j skipped)
    (legal : LegalReplace I d p L) (edge_ : Boundary.Edge I d p L) :
    j=0 ∧ skipped=[] := by
  obtain ⟨⟨left,right,cut,no⟩,pure_⟩ := edge_
  rcases path with ⟨_,_,cost⟩|⟨_,U,V,P,Q,_,eq,plan⟩
  · exact cost
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  refine Boundary.pure_survey plan pure_ ?_
  intro z mem m
  exact no ⟨z,mem,Tie.existed legal (advance_guard cut mem).1 m⟩

theorem raw (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (edge_ : Boundary.Edge I d p L) :
    ∃F t es loc,(Rebound.algorithm d).Runs s t (3897+537*L.length+551*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨F,j,bad,path⟩ := Swing.receipt ready law legal away dis
  obtain ⟨rfl,rfl⟩ := cheap path legal edge_
  obtain ⟨t,es,loc,run,rest⟩ :=
    Rebound.runs_with initial law tab arg root packet legal away dis private_ path
  exact ⟨F,t,es,loc,by simpa [Rebound.charge] using run,rest⟩

end Zig.Peel

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

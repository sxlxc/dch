module

public import DCH.Merger.Machine.ScanPivotNativeHandoffFinal
import Mathlib.Tactic

/-! Sufficient per-request geometric conditions are checked on the logical chain. The PM takes only its directory, registers and packet. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {o o' c c' : Spot} {a₀ a₁ : PositionPair}

inductive Move (I : Inputs) (d : Bool) (p : Point) (L : List Point) (o c : Spot) : Spot → Spot → Prop
  | edit {left right : List Point} {y : Point}
      (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
      (pass : Enter I d left y o) : Move I d p L o c (.vertex y) c
  | handoff {left right : List Point} {u y : Point}
      (cut : I.visible=(left++[u])++p::y::right) (low : u∈I.side d) (high : y∈I.side (!d))
      (from_ : Stride.Origin I d (left++[u]) y o) (pass : Returning p y c) :
      Move I d p L o c (.across y) (.vertex y)
  | isolated {left right : List Point} {o' c' : Spot} (cut : I.visible=left++p::right)
      (no : ¬Same I d right) (off : ¬Trigger I d left right)
      (pass : Stride.Passage I d p L o o') (parked : Parked o')
      (shift : Shift c c') (park : Parked c') : Move I d p L o c o' c'
  | finish (live : o≠.done) : Move I d p L o c .done .done

def Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : PositionPair) :=
  Move I d p L (a d) (a (!d)) (b d) (b (!d))

theorem combined (path : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Match wallet a₀) (pass : Motion I d p L a₀ a₁) :
    Match new_ a₁ ∧
    180*k+150*j+320*skipped.length+total target_ F new_ a₁≤total I f wallet a₀+1760+1420*L.length := by
  have bill {o' c' : Spot} (step : Move I d p L (a₀ d) (a₀ (!d)) o' c') :
      Invoice I d p L f wallet F new_ k j skipped (a₀ d) (a₀ (!d)) o' c' := by
    cases step with
    | edit cut h src => exact ordinary path ready law valid legal away dis cut h (live _) (live _) src
    | handoff cut low high src ret =>
      exact transfer path ready law valid legal away dis cut low high (live _) (live _) src ret
    | isolated cut no off pass park shift rest =>
      exact isolated path ready law valid legal away dis cut no off (live _) (live _) pass park shift rest
    | finish active => exact ending path ready.legal law valid legal away dis active
  obtain ⟨active,idle,direct,rest⟩ := bill pass
  constructor
  · intro g
    by_cases side : g=d
    · exact side ▸ active
    have id : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    exact id ▸ idle
  · rw [split d,split (I:=I) d];omega

theorem billed (e : Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (live : Match wallet a₀) (pass : Motion I d p L a₀ a₁) :
    ∃F new_ k j skipped t es loc e' time,Receipt I d p L f wallet F new_ k j skipped ∧
      (algorithm d).Runs (wide s start wallet e) (wide t loc new_ e') time
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F ∧ Match new_ a₁ ∧
      time+total target_ F new_ a₁≤total I f wallet a₀+5760*(1+L.length+(fresh_).length) := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,e',path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    runs e initial valid law tab arg root packet legal away dis private_
  obtain ⟨held,fee⟩ := combined path ready law valid legal away dis live pass
  exact ⟨F,new_,k,j,skipped,t,es,loc,e',_,path,go,⟨reg,ready⟩,res,out,next_,law',fields,held,by omega⟩

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

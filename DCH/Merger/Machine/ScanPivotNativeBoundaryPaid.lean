module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryPark
import Mathlib.Tactic

/-! A retained boundary may be used by a later call on either side. The proof uses the original Handoff PM program. -/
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

inductive Move (I : Inputs) (d : Bool) (p : Point) (L : List Point) (o c : Position) : Position → Position → Prop
  | edit {left right : List Point} {y : Point}
      (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
      (pass : Enter I d left y (mark o)) : Move I d p L o c (.regular (.vertex y)) c
  | handoff {v' : Spot} {left right : List Point} {u y : Point}
      (cut : I.visible=(left++[u])++p::y::right) (low : u∈I.side d) (high : y∈I.side (!d))
      (from_ : Depart I d p L (left++[u]) y o v') (pass : Return I d p y c) :
      Move I d p L o c (.regular v') (.saved y)
  | isolated {left right : List Point} {o' c' : Spot} (cut : I.visible=left++p::right)
      (no : ¬Same I d right) (off : ¬Trigger I d left right)
      (pass : Stride.Passage I d p L (mark o) o') (parked : Parked o')
      (shift : Shift (mark c) c') (park : Parked c') : Move I d p L o c (.regular o') (.regular c')
  | finish (live : mark o≠.done) : Move I d p L o c (.regular .done) (.regular .done)
  | wait {left right : List Point} (cut : I.visible=left++p::right) (no : ¬Same I d right)
      (off : ¬Trigger I d left right) (single : Pure I d p L) :
      Move I d p L o c (.regular (pause o)) (.regular (pause c))
  | edge (pass : Edge I d p L) : Move I d p L o c (.regular .done) (.regular .done)

def Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : Marks) :=
  Move I d p L (a d) (a (!d)) (b d) (b (!d))

theorem combined (path : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Match wallet a₀) (pass : Motion I d p L a₀ a₁) :
    Match new_ a₁ ∧
    180*k+150*j+320*skipped.length+total target_ F new_ a₁≤total I f wallet a₀+1760+1420*L.length := by
  have bill {o' c' : Position} (step : Move I d p L (a₀ d) (a₀ (!d)) o' c') :
      Bill I d p L f wallet F new_ k j skipped (a₀ d) (a₀ (!d)) o' c' := by
    cases step with
    | edit cut h src => exact ordinary path ready law valid legal away dis cut h (live _) (live _) src
    | handoff cut low high src ret =>
      exact transfer path ready law valid legal away dis cut low high (live _) (live _) src ret
    | isolated cut no off pass park shift rest =>
      exact convert (Handoff.isolated path ready law valid legal away dis cut no off (live _) (live _)
          pass park shift rest) ready.legal (was_exclusive away dis) valid (live _) (live _)
    | finish active =>
      exact convert (Handoff.ending path ready.legal law valid legal away dis active) ready.legal
        (was_exclusive away dis) valid (live _) (live _)
    | wait cut no off single =>
      exact wait path ready.legal valid legal away dis cut no off (live _) (live _) single
    | edge pass =>
      obtain ⟨rfl,rfl,rfl⟩ := free path legal pass
      exact ⟨trivial,trivial,by simp [credit,Handoff.reserve,Anchor.potential],
        by simp [credit,Handoff.reserve,Anchor.potential]⟩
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
    ∃F new_ k j skipped t es loc e' time,Handoff.Receipt I d p L f wallet F new_ k j skipped ∧
      (Handoff.algorithm d).Runs (wide s start wallet e) (wide t loc new_ e') time
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F ∧ Match new_ a₁ ∧
      time+total target_ F new_ a₁≤total I f wallet a₀+5760*(1+L.length+(fresh_).length) := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,e',path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    Handoff.runs e initial valid law tab arg root packet legal away dis private_
  obtain ⟨held,fee⟩ := combined path ready law valid legal away dis live pass
  exact ⟨F,new_,k,j,skipped,t,es,loc,e',_,path,go,⟨reg,ready⟩,res,out,next_,law',fields,held,by omega⟩

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

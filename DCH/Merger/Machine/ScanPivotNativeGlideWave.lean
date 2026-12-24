module

public import DCH.Merger.Machine.ScanPivotNativeGlideSequence
import Mathlib.Tactic

/-! Each paid advance survives either the next use of the guard or its deletion. Mixed reports leave only the residual skips. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ}

def Wave (d : Bool) : Point → Inputs → List Request → Point → Prop
  | x,_,[],y => x=y
  | x,I,e::es,y => ∃z,e.side=d ∧ Next I d e.point z ∧ (x=e.point ∨ x=z) ∧ Wave d z (e.next I) es y

def Stretch (d : Bool) : Point → Inputs → List Request → Point → Prop
  | x,_,[],y => x=y
  | x,I,e::es,y => ∃z,e.side=d ∧ Screened I d e.point z ∧ (x=e.point ∨ x=z) ∧ Stretch d z (e.next I) es y

theorem Executes.wave (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Wave d x before.input jobs y) :
    150*j+credit after.input F d y≤credit before.input f d x := by
  induction run generalizing x with
  | nil => obtain rfl : x=y := h; simp
  | cons head _ ih =>
    obtain ⟨z,rfl,high,pos,rest⟩ := h
    have fee := (head.warm high pos).1
    rw [←head.update] at rest
    have later := ih rest
    omega

theorem Executes.paid_climb (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Wave d x before.input jobs y) :
    time+credit after.input F d y≤credit before.input f d x+
      2077*units before.input jobs+320*skipped.length := by
  have fee := run.wave h
  have bill := run.bounds.2.2.1
  omega

theorem Executes.amortized (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Stretch d x before.input jobs y) :
    time+credit after.input F d y≤credit before.input f d x+2077*units before.input jobs := by
  induction run generalizing x with
  | nil => obtain rfl : x=y := h;simp [units]
  | cons head _ ih =>
    obtain ⟨z,rfl,screen,pos,rest⟩ := h
    have fee := head.paid screen pos
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

theorem amortized (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (h : Screened I d p y) (pos : x=p ∨ x=y) :
    ∃F j t es loc time,Receipt I d p L f F j [] ∧
      (algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+credit target_ F d y≤credit I f d x+2068*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    runs initial law tab arg root packet legal away dis private_
  have high : Next I d p y := by
    obtain ⟨own,l,r,cut,_⟩ := h
    exact ⟨own,l,r,cut⟩
  have ⟨cost,zero⟩ := path.warm ready law legal away dis high pos
  obtain rfl := zero h
  exact ⟨F,j,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by simp only [List.length_nil];omega⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

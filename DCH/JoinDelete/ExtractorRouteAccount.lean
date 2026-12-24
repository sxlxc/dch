module

public import DCH.JoinDelete.ExtractorRouteRestore
import Mathlib.Tactic

/-! Charge both report walks to the same execution and pay for the reserve at creation. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

variable {w v : Local} {ans out : CallResult Cache} {x' y' : Site}
local notation "first_" => (x.movedTo w.heap)
local notation "other_" => (y.movedTo w.heap)

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

def equity (x y : Site) := potential x y+32*x.hidden

def throughReturn (ans out : CallResult Cache) :=
  deleteTime ans out+1+1+1+(32*(ans.output.length+out.output.length)+55)

theorem Removed.fullCharge (run : removed_) (k : Storage) :
    throughReturn ans out+equity (x'.movedTo k) (y'.movedTo k)≤equity x y+
      (rate (Port.revised Books.rate)+111)*(1+out.output.length) := by
  have bound := run.charge
  have count : x'.hidden+ans.output.length≤x.hidden+0 := run.calls.lower.hidden
  change throughReturn ans out+(potential (x'.movedTo v.heap) y'+32*x'.hidden)≤_
  rw [throughReturn,deleteTime,equity,Nat.add_mul]
  rw [Nat.add_mul] at bound
  omega

theorem Removed.price (run : removed_) (k : Storage) :
    let lo := newlyVisible (oldSet_∪R) (newSet_∪R)
    let hi := newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)
    50+1+ans.time+1+3+1+1+1+out.time+1+(32*(lo.length+hi.length)+55)+
        equity (x'.movedTo k) (y'.movedTo k)≤equity x y+
      (rate (Port.revised Books.rate)+111)*(1+hi.length) := by
  have pay := run.fullCharge k
  rw [throughReturn,run.calls.inner,run.calls.report,List.length_map,List.length_map,deleteTime,spent] at pay
  dsimp only
  omega

variable {m n n' k' : Mem} {thirdRoot N V l' r' : ℕ} {S : Finset Point}
  {init₀ init₁ : CallResult Cache} {slots : Point → List ℕ}
local notation "init_" => Initialized D m l r thirdRoot S R U N V n n' x y init₀ init₁
local notation "wired_" => Wired D m l r thirdRoot S R U N V slots n n' k' x y init₀ init₁
local notation "lowSite_" => (x.movedTo k'.heap)
local notation "topSite_" => (y.movedTo k'.heap)

theorem Wired.fullDeposit (joined : wired_) :
    ∃l' r' A B,Attached D m.heap (x.movedTo n'.heap) y n' l' r' (S∪R) U A B slots k' ∧
    setupTime init₀ init₁ A B+equity lowSite_ topSite_≤(birthRate Books.rate+96)*(1+N+V) := by
  obtain ⟨l',r',A,B,act,bound_⟩ := joined.links
  obtain ⟨_,_,_,_,child,_⟩ := joined.init.run
  obtain ⟨_,_,_,_,actual,_⟩ := child.actual
  have amount : RimDelete.count x.input=N := by rw [child.input];exact actual.execution.amount
  have size : (lowSite_).hidden≤N := (Nat.sub_le _ _).trans amount.le
  refine ⟨l',r',A,B,act,?_⟩
  rw [equity,Nat.add_mul]
  rw [Nat.add_mul] at bound_
  omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

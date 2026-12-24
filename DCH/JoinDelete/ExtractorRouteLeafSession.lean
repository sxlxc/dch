module

public import DCH.JoinDelete.ExtractorRouteBootstrap
import Mathlib.Tactic

/-! Creation and the complete history, including marked-root cleanup, use one loop of base addresses. -/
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
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

variable {m n n' k' z' b₀ : Mem} {thirdRoot l' r' : ℕ} {third P Q : List Cell}
  {ans out : CallResult Cache}
local notation "all_" => (xs++B++third)
local notation "heads_" => (localVisible (leafPoints xs) R U)

local notation "scale_" => (1+(xs.length+B.length)+third.length)
local notation "alive_" => (fun _ : Point => true)
local notation "unit_" => (rate (Port.revised Books.rate)+133)



private theorem combineBill {w c u v a b : ℕ} (initial : w+u≤a) (steps : c+v≤u+b) :
    w+c+v≤a+b := by omega

private theorem combineSpace {w c u s h n r : ℕ} (initial : w≤s+(startCap r+4)*h)
    (new : c≤u+n) (bound_ : u≤s+capacityRate r*h) :
    max w c≤s+capacityRate r*h+n := by
  have le : startCap r+4≤capacityRate r := Nat.le_add_right ..
  exact max_le (initial.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans (Nat.le_add_right ..)))
    (new.trans (Nat.add_le_add_right bound_ _))

variable {ps : List Point}

/-- Start with three child roots. Delete any duplicate-free list of
points of the first leaf using the original base locators. -/
theorem leafSession (m : Mem) (leaf : Promote.Leaf D m.heap l xs)
    (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (right : JoinVisibility.HullList D m.heap R B) (other : JoinVisibility.HullList D m.heap U third)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (low : Disjoint (leafPoints xs) R) (high : Disjoint (leafPoints xs∪R) U)
    (owners : Owners m.heap l xs) (old : Based D m.heap pool_ slots)
    (clear : Clear pool_ slots l xs) (flags : Signals D m.heap pool_ alive_ heads_)
    (nd : ps.Nodup) (hit : ∀q∈ps,q∈leafPoints xs) :
    ∃g cur work peak final_ cost high_,
      Startup D m l r thirdRoot xs B third R U slots g cur ((UpperChain pool_).map D.base) work peak ∧
      Session g cur alive_ (ps.map D.base) final_
        ((answers pool_ ps).map (List.map D.base)) cost high_ ∧
      g.dir=D ∧ g.Settled (switchedOff alive_ ps) final_ ∧
      remainingSet (g.store final_) (switchedOff alive_ ps)=pool_ \ ps.toFinset ∧
      work+cost+g.balance unit_ (switchedOff alive_ ps) final_≤
        (birthRate Books.rate+144)*scale_+(3*unit_+34)*(ps.length+outputSize (answers pool_ ps)) ∧
      outputSize (answers pool_ ps)≤(obscured pool_).card ∧
      max peak high_≤m.size+capacityRate Books.rate*scale_+(pool_).card := by
  obtain ⟨g,cur,work,peak,start,ready,store_,dir,dom,cells,fee,space,capacity⟩ :=
    startLeaf m leaf rhs last right other leftReg rightReg low high owners old clear flags
  have legal : Eligible alive_ cur ps := ⟨nd,fun q hq => ⟨cells ▸ hit q hq,rfl⟩⟩
  obtain ⟨z,cost,high_,session,settled,points,time,_,upper⟩ := Route.history ready legal
  rw [store_,all_remaining] at session points time
  rw [dom] at upper
  unfold encoded at session
  rw [dir] at session
  refine ⟨g,cur,work,peak,z,cost,high_,start,session,dir,settled,points,
    combineBill fee time,answers_bound ..,combineSpace (r:=Books.rate) space upper capacity⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

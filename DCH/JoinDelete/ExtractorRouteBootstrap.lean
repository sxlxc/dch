module

public import DCH.JoinDelete.ExtractorRouteCascadeHistory
public import DCH.JoinDelete.ExtractorRouteCapacity
import Mathlib.Tactic

/-! Initialize a session and pay for both managers from the lengths of the three child hulls. -/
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

def boot (h : Storage) (x y : Site) (slots : Point → List ℕ) (xs : List Cell) (z : Mem) : Cursor :=
  ⟨h,x.movedTo z.heap,y.movedTo z.heap,slots,xs,Store.base (K:=4) z,0,0⟩

def routeOf (D : Physical.Directory) (xs : List Cell) (R U : Finset Point) (l' r' l : ℕ) : Route :=
  ⟨D,leafPoints xs∪R∪U,l',r',l,R,U,false,false⟩

/-- The initiation relation records both the returned root and the
actual base addresses of its hull. The terminal store feeds the next call. -/
def Startup (D : Physical.Directory) (m : Mem) (l r thirdRoot : ℕ) (xs B third : List Cell)
    (R U : Finset Point) (slots : Point → List ℕ) (g : Route) (s : Cursor)
    (handles : List ℕ) (work high : ℕ) :=
  ∃b₀ n n' k' z' x y ans out l' r' P Q,
    Opened D m l r thirdRoot xs B third R U slots b₀ n n' k' z' x y ans out l' r' P Q ∧
    g=routeOf D xs R U l' r' l ∧ s=boot b₀.heap x y (added (added slots P) Q) xs z' ∧
    z'.reg 0=head Q ∧ z'.reg 13=.ptr r' ∧ Chain z'.heap 1 Q ∧ Q.map Cell.base=handles ∧
    work=openingCost (xs++B++third).length ans out P Q ∧
    high=max m.size (footprint b₀ n z' x y ans out)

theorem all_remaining (F : Finset Point) : remainingSet F alive_=F := by
  simp [remainingSet]

theorem startLeaf (m : Mem) (leaf : Promote.Leaf D m.heap l xs)
    (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (right : JoinVisibility.HullList D m.heap R B) (other : JoinVisibility.HullList D m.heap U third)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (low : Disjoint (leafPoints xs) R) (high : Disjoint (leafPoints xs∪R) U)
    (owners : Owners m.heap l xs) (old : Based D m.heap pool_ slots)
    (clear : Clear pool_ slots l xs) (flags : Signals D m.heap pool_ alive_ heads_) :
    ∃g cur work peak,
      Startup D m l r thirdRoot xs B third R U slots g cur ((UpperChain pool_).map D.base) work peak ∧
      g.Settled alive_ cur ∧ g.store cur=pool_ ∧ g.dir=D ∧ g.domain=pool_ ∧ cur.cells=xs ∧
      work+g.balance unit_ alive_ cur≤(birthRate Books.rate+144)*scale_ ∧
      peak≤m.size+(startCap Books.rate+4)*scale_ ∧ cur.room≤m.size+capacityRate Books.rate*scale_ := by
  obtain ⟨b₀,n,n',k',z',x,y,ans,out,l',r',P,Q,steps,hd,root,ch,_,names,ready,clean,cost,space⟩ :=
    openLeaf m leaf rhs last right other leftReg rightReg low high owners old clear flags
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [all_remaining] at names
  let g := routeOf D xs R U l' r' l
  let s := boot b₀.heap x y (added (added slots P) Q) xs z'
  refine ⟨g,s,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,steps,rfl,rfl,hd,root,ch,names,rfl,rfl⟩,
    ⟨⟨ready,rfl⟩,clean,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl,?_,space,?_⟩
  · rw [Route.balance,Route.backlog,all_remaining,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact cost
  have sz : b₀.size≤m.size := steps.remove.output_size
  have bound := steps.wire.capacity (z:=z') steps.publish.output_size
  exact max_le (Nat.zero_le _) (bound.trans (Nat.add_le_add_right sz _))

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

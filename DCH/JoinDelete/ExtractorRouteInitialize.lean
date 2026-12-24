module

public import DCH.JoinDelete.ExtractorRouteAbove
import Mathlib.Tactic

/-! Both births, including their interaction and initial credits, cost linear time and peak space in the three input lengths. -/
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

variable {S R U : Finset Point} {m n : Mem} {node N : ℕ} {cells : List Cell}
  {ans : CallResult Cache}
open Merger.Physical.BridgeCode (exclusive)

variable {m' n' : Mem} {node' l' r' N' : ℕ} {cells' : List Cell} {ans' : CallResult Cache}
local notation "child_" => Born D m n node l r S R N cells x ans
local notation "parent_" => Born D m' n' node' l' r' (S∪R) U N' cells' y ans'

open Merger.Physical.BridgeCode (Script assign)
variable {thirdRoot : ℕ} {third : List Cell}

def startSpace (m n : Mem) (x : Site) (ans out : CallResult Cache) :=
  max (m.size+ans.peak) (n.size+out.peak+ops.space x.data)

def startCap (r : ℕ) := 2*bound r+4

private theorem paid {r a b sa sb n t v : ℕ}
    (first : a+sa≤r*(1+n)) (other : b+sb≤r*(1+(t+v))) (count : t≤n) :
    a+3+b+(sa+sb)≤combined r*(1+n+v) := by
  have x := first.trans (Nat.mul_le_mul_left r (show 1+n≤1+n+v by omega))
  have y := other.trans (Nat.mul_le_mul_left r (show 1+(t+v)≤1+n+v by omega))
  rw [combined,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem space_start {r a b s n t v m k : ℕ}
    (first : a≤Port.enlarge r*(1+n)) (other : b≤Port.enlarge r*(1+(t+v)))
    (old : s≤bound r*(1+n)) (count : t≤n) (room : k≤m+3*n+4) :
    max (m+a) (k+b+s)≤m+startCap r*(1+n+v) := by
  have rate : Port.enlarge r≤bound r := by unfold Port.enlarge bound;omega
  have x := first.trans (Nat.mul_le_mul rate (show 1+n≤1+n+v by omega))
  have y := other.trans (Nat.mul_le_mul rate (show 1+(t+v)≤1+n+v by omega))
  have z := old.trans (Nat.mul_le_mul_left _ (show 1+n≤1+n+v by omega))
  rw [startCap,Nat.add_mul,Nat.mul_assoc]
  omega

theorem Born.count (born : child_) : cells.length≤N := by
  obtain ⟨_,_,_,_,act,_⟩ := born.actual
  have total := act.execution.amount
  have count := RimDelete.visible_count (inputsAt false S R)
  rw [inputsAt_visible,←born.hull.points,List.length_map,total] at count
  exact count

structure Initialized (D : Physical.Directory) (m : Mem) (l r thirdRoot : ℕ)
    (S R U : Finset Point) (N V : ℕ) (n n' : Mem) (x y : Site)
    (ans out : CallResult Cache) : Prop where
  run : ∃node node' cells cells',
    Born D m n node l r S R N cells x ans ∧
    (position.code 0).Runs (n.extend (fun _ : Fin 1 => .ptr thirdRoot))
      (staged n thirdRoot) 3 n.size ∧
    Born D (loaded n thirdRoot) n' node' node thirdRoot (S∪R) U
      (cells.length+V) cells' y out
  state : Pair D (x.movedTo n'.heap) y
  shape : Disjoint S R ∧ Disjoint (S∪R) U
  time : ans.time+3+out.time+(credit x.data+credit y.data)≤
    combined (Port.totalRate Books.rate)*(1+N+V)
  space : startSpace m n x ans out≤m.size+startCap Books.rate*(1+N+V)

theorem startPair (m : Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (left : JoinVisibility.HullList D m.heap S A) (right : JoinVisibility.HullList D m.heap R B)
    (other : JoinVisibility.HullList D m.heap U third)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (low : Disjoint S R) (high : Disjoint (S∪R) U) :
    ∃n n' x y ans out,Initialized D m l r thirdRoot S R U (A.length+B.length) third.length
      n n' x y ans out := by
  obtain ⟨n,node,cells,x,ans,born⟩ := birth m lhs rhs left right leftReg rightReg low
  obtain ⟨n',node',cells',y,out,next,pair⟩ := born.above last other high
  exact ⟨n,n',x,y,ans,out,⟨node,node',cells,cells',born,(position_runs _ _).1,next⟩,
    pair,⟨low,high⟩,paid born.work next.work born.count,
    space_start born.peak next.peak born.live born.count born.size⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

module

public import DCH.JoinDelete.ExtractorRoutePrepare
import Mathlib.Tactic

/-! From three child roots with visibility bits to an advertised pair ready to accept a base locator. -/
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

/-- Time of the three input scans, the two constructors, both locator
walks and the advertisement of the root. Includes each transfer. -/
def openingCost (N : ℕ) (a b : CallResult Cache) (P Q : List Cell) :=
  5*N+37+1+setupTime a b P Q+1+(5*Q.length+9)

structure Opened (D : Physical.Directory) (m : Mem) (l r thirdRoot : ℕ)
    (xs B third : List Cell) (R U : Finset Point) (slots : Point → List ℕ)
    (b₀ n n' k' z' : Mem) (x y : Site) (ans out : CallResult Cache)
    (l' r' : ℕ) (P Q : List Cell) : Prop where
  remove : prepare.Runs (m.extend (fun _ : Fin 1 => .ptr thirdRoot))
    (b₀.extend (fun _ : Fin 1 => .ptr thirdRoot)) (5*(xs++B++third).length+37) m.size
  wire : Wired D b₀ l r thirdRoot (leafPoints xs) R U (xs.length+B.length) third.length
    slots n n' k' x y ans out
  attach : Attached D b₀.heap (x.movedTo n'.heap) y n' l' r' (leafPoints xs∪R) U P Q slots k'
  publish : (advertise.bank 4).Runs k' z' (5*Q.length+9) k'.size

theorem openLeaf (m : Mem) (leaf : Promote.Leaf D m.heap l xs)
    (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (right : JoinVisibility.HullList D m.heap R B) (other : JoinVisibility.HullList D m.heap U third)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (low : Disjoint (leafPoints xs) R) (high : Disjoint (leafPoints xs∪R) U)
    (owners : Owners m.heap l xs) (old : Based D m.heap pool_ slots)
    (clear : Clear pool_ slots l xs) (flags : Signals D m.heap pool_ live heads_)
    (leftClean : CleanTop (leafPoints xs) live) (rightClean : CleanTop R live) (otherClean : CleanTop U live) :
    ∃b₀ n n' k' z' x y ans out l' r' P Q,
      Opened D m l r thirdRoot xs B third R U slots b₀ n n' k' z' x y ans out l' r' P Q ∧
      z'.reg 0=head Q ∧ z'.reg 13=.ptr r' ∧ Chain z'.heap 1 Q ∧
      Q.map Cell.point=UpperChain (remainingSet pool_ live) ∧
      Q.map Cell.base=(UpperChain (remainingSet pool_ live)).map D.base ∧
      Signalled D b₀.heap (x.movedTo z'.heap) (y.movedTo z'.heap) pool_ (added (added slots P) Q) l' r' l xs R U false false live ∧
      CleanTop pool_ live ∧
      openingCost (all_).length ans out P Q+equity (x.movedTo z'.heap) (y.movedTo z'.heap)≤(birthRate Books.rate+144)*scale_ ∧
      max m.size (footprint b₀ n z' x y ans out)≤m.size+(startCap Books.rate+4)*scale_ := by
  obtain ⟨b₀,prep,dark,fr,size,leftReg',rightReg'⟩ :=
    prepare_runs leaf.thread rhs last leftReg rightReg
  have blank := dark.reset old leaf right other flags
  have catalog := fr.based old
  have t := fr.thread rhs
  have u := fr.thread last
  have obj := fr.leaf leaf
  obtain ⟨n,n',k',x,y,ans,out,wire⟩ := wireLeaf b₀ obj t u
    ⟨t.cells,right.points,right.handles⟩ ⟨u.cells,other.points,other.handles⟩
    leftReg' rightReg' low high (slots:=slots) (fun q hq => (catalog _ hq).2)
  have kept : Owners b₀.heap l xs := fun c hc =>
    (fr.fields _ 2 (by decide) (by decide)).trans (owners _ hc)
  obtain ⟨l',r',P,Q,z',act,go,_,hd,root,chain,fixed,ready,fee⟩ :=
    wire.light obj kept catalog clear blank
  have clean := (leftClean.union rightClean).union otherClean
  have data := act.setup.right.points.trans clean.exact.symm
  refine ⟨b₀,n,n',k',z',x,y,ans,out,l',r',P,Q,⟨prep,wire,act,go⟩,
    hd,root,chain,data,?_,ready,clean,?_,?_⟩
  · rw [←data,List.map_map]
    exact List.map_congr_left act.setup.right.handles
  · rw [openingCost,List.length_append,List.length_append]
    rw [Nat.add_mul] at fee ⊢
    omega
  have cap := wire.peak
  rw [size] at cap
  refine max_le (Nat.le_add_right ..) ?_
  rw [footprint,fixed]
  exact cap

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

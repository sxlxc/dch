module

public import DCH.JoinDelete.ExtractorRouteLookup
import Mathlib.Tactic

/-! Creation and point-driven removal along two successive ordinary merger levels. -/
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

variable {m n n' k' : Mem} {thirdRoot N V l' r' : ℕ}
  {init₀ init₁ : CallResult Cache} {slots : Point → List ℕ}
local notation "init_" => Initialized D m l₀ r thirdRoot oldSet_ R U N V n n' x y init₀ init₁
local notation "wired_" => Wired D m l₀ r thirdRoot oldSet_ R U N V slots n n' k' x y init₀ init₁
local notation "lowSite_" => (x.movedTo k'.heap)
local notation "topSite_" => (y.movedTo k'.heap)

variable {src : Entry}
local notation "call_" =>
  Removed D m.heap lowSite_ topSite_ u l₀ pre pivot post R U false false i j w t v x' y' ans out
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

def deleteTime (ans out : CallResult Cache) := 6+1+spent ans out

/-- The bound uses only the last report. The lower report can be arbitrarily
long and enters the change of potential through the hidden lower inputs. -/
theorem Wired.remove (joined : wired_) (leaf : Promote.Leaf D m.heap l₀ (leaf_))
    (owner : FingerTree.Code.read m.heap pivot.base 2=some (.ptr l₀))
    (entry : src.heap=k'.heap) (base : src.reg 0=.ptr pivot.base)
    (hit : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    ∃u i j w t v x' y' ans out,
      locateAndErase.Runs src (prepared w i j) 50 src.size ∧
      Removed D m.heap lowSite_ topSite_ u l₀ pre pivot post R U false false
        i j w t v x' y' ans out ∧
      out.output=(news_).map y'.handle ∧ out.output.map (peek v.heap)=(news_).map some ∧
      (∀q∈x.input.visible,q∈x'.input.visible → x'.handle q=x.handle q) ∧
      (∀q∈y.input.visible,q∈y'.input.visible → y'.handle q=y.handle q) ∧
      Pair D (x'.movedTo v.heap) y' ∧
      deleteTime ans out+potential (x'.movedTo v.heap) y'≤potential lowSite_ topSite_+
        (rate (Port.revised Books.rate)+53)*(1+(news_).length) ∧
      deletePeak src lowSite_ topSite_ x' w t i j ans out≤
        src.size+combined cap_*room lowSite_ topSite_ (eraseAt false pivot.point) := by
  obtain ⟨u,i,j,start,selected,read_,heap⟩ := joined.lookup leaf owner entry base hit
  obtain ⟨w,t,v,x',y',ans,out,run⟩ := start.remove selected
  obtain ⟨report,decode,kept,ready⟩ := run.final_output
  refine ⟨u,i,j,w,t,v,x',y',ans,out,run.erase read_ heap,run,report,decode,
    run.calls.lower.public.2.2.2,kept,ready,?_,run.peak heap⟩
  have pay := run.charge
  rw [report,List.length_map,Nat.add_mul] at pay
  rw [deleteTime,Nat.add_mul]
  omega

/-- Public creation from three represented children. The first child's
source is a leaf, and the other two children can be subtrees. -/
theorem wireLeaf (m : Mem) {third : List Cell} (leaf : Promote.Leaf D m.heap l₀ xs)
    (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (right : JoinVisibility.HullList D m.heap R B) (other : JoinVisibility.HullList D m.heap U third)
    (leftReg : m.reg 12=.ptr l₀) (rightReg : m.reg 15=.ptr r)
    (low : Disjoint (leafPoints xs) R) (high : Disjoint (leafPoints xs∪R) U)
    (earlier : Earlier D m.heap (leafPoints xs∪R) U slots) :
    ∃n n' k' x y a b, Wired D m l₀ r thirdRoot (leafPoints xs) R U
      (xs.length+B.length) third.length slots n n' k' x y a b := by
  have lhs : JoinVisibility.HullList D m.heap (leafPoints xs) xs :=
    ⟨leaf.thread.cells,leaf.points,leaf.bases⟩
  obtain ⟨n,n',x,y,a,b,init⟩ :=
    startPair m leaf.thread rhs last lhs right other leftReg rightReg low high
  obtain ⟨k',setup⟩ := init.wire earlier
  exact ⟨n,n',k',x,y,a,b,setup⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

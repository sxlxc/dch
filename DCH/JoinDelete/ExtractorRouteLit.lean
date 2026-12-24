module

public import DCH.JoinDelete.ExtractorRouteLights
import Mathlib.Tactic

/-! The final publication returns a signalled path, the original report chain and its public locators on the final heap. -/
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

open LocatorStack (Stack BatchFrame After)
variable {slots : Point → List ℕ} {F : Finset Point}
local notation "client_" => (restricted h w.heap)
local notation "mid_" => newlyVisible (oldSet_∪R) (newSet_∪R)
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

variable {dst : Entry}
local notation "start_" => (v.extend (held j (t.reg 0)))
local notation "restored_" => Restored D client_ (x'.movedTo v.heap) y' slots
  mid_ news_ (t.reg 0) (v.reg 0) A B F l r start_ dst
local notation "passed_" => Passed first_ other_ (x'.movedTo v.heap) y' A B

variable {src : Entry}
local notation "active_" => Active D h x y F slots l r l₀ (leaf_) R U sd d
local notation "afterX_" => (x'.movedTo dst.heap)
local notation "afterY_" => (y'.movedTo dst.heap)
local notation "current_" => Active D client_ afterX_ afterY_ F (added (added slots A) B)
  l r l₀ (without_) R U sd d
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst


local notation "previous_" => (oldSet_∪R∪U)
local notation "later_" => (newSet_∪R∪U)
theorem Active.pinned_run (ok : active_) (entry : src.heap=x.heap) (arg : src.reg 0=.ptr (D.base pivot.point))
    (hit : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    ∃u i j w t v x' y' ans out A B dst,
      Exited D h x y F slots l r l₀ pre pivot post R U sd d src u i j w t v x' y' ans out A B dst ∧
      Pinned h x y slots l r pivot.point i j := by
  obtain ⟨u,i,j,down,pin,sel,go,heap⟩ := ok.find entry arg hit
  obtain ⟨w,t,v,x',y',ans,out,run⟩ := down.remove sel
  obtain ⟨A,B,dst,frame,post⟩ := run.publish pin ok.index ok.clear ok.cover
  exact ⟨u,i,j,w,t,v,x',y',ans,out,A,B,dst,⟨ok,entry,arg,go,run.erase go heap,
    run,saveHead_runs _ _ _,frame,post,run.again frame post ok,run.fullPeak heap⟩,pin⟩


theorem Exited.removal (act : exit_) : Removal (fun _ => true) previous_ later_ pivot.point := by
  have g := act.removed.descent.geometry (fun _ => true)
  exact (g.removal.union (Finset.disjoint_left.mp g.low g.present)).union
    (Finset.disjoint_left.mp g.high (Finset.mem_union_left _ g.present))

structure Signalled (D : Physical.Directory) (h : Storage) (x y : Site) (F : Finset Point)
    (slots : Point → List ℕ) (l r l₀ : ℕ) (xs : List Cell) (R U : Finset Point)
    (sd d : Bool) (live : Point → Bool) : Prop where
  path : Active D h x y F slots l r l₀ xs R U sd d
  homes : Homes D h F
  flags : Signals D x.heap F live (fun q => q∈UpperChain (leafPoints xs∪R∪U))

theorem Exited.advertise (act : exit_) (pin : Pinned h x y slots l r pivot.point i j)
    (homes : Homes D h F)
    (old : Signals D x.heap F live (fun q => q≠pivot.point ∧ q∈UpperChain previous_)) :
    ∃z : Entry,Site.advertise.Runs dst z (5*(news_).length+9) dst.size ∧
      z.reg 0=head B ∧ Chain z.heap 1 B ∧ (∀c∈B,c.base=D.base c.point) ∧
      z.size=dst.size ∧
      Signalled D client_ (x'.movedTo z.heap) (y'.movedTo z.heap) F
        (added (added slots A) B) l r l₀ (without_) R U sd d live ∧
      out.output.map (peek z.heap)=(news_).map some := by
  obtain ⟨owns,bits⟩ := act.kept_bits pin homes
  obtain ⟨head_,chain,data,report,_⟩ := act.result
  obtain ⟨z,go,first,done_,effect,size⟩ := advertise_runs head_ chain
  have bases := act.posted.before.upper.names
  have inside (c : Cell) (mem : c∈B) : c.base∈(client_).keys := by
    rw [bases _ mem]
    have inList : c.point∈news_ := data ▸ List.mem_map_of_mem mem
    exact owns _ (act.ready.cover (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp inList).1)))
  have active := (effect.bits chain inside).active act.ready
  have signals := effect.signals act.ready.index data bases act.ready.cover act.removal (old.same bits)
  rw [show B.length=(news_).length by simpa using congrArg List.length data] at go
  refine ⟨z,go,first,done_,bases,size,⟨active,owns,signals⟩,?_⟩
  rw [report,List.map_map]
  apply List.map_congr_left
  intro q hq
  have seen : q∈y'.input.visible := by
    rw [act.removed.calls.high,inputsAt_visible]
    exact (List.mem_filter.mp hq).1
  exact active.pair.pair.right.physical.resident.1.valid q seen

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

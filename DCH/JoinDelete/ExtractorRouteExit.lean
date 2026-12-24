module

public import DCH.JoinDelete.ExtractorRouteAccess
import Mathlib.Tactic

/-! Complete deletion of a visible point through two ordinary mergers, including installation of both reports. -/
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

/-- One sequence of costed operations. The routine handling the caller's
registers and lists shares its heap with the two calls of the merger. -/
structure Exited (D : Physical.Directory) (h : Storage) (x y : Site) (F : Finset Point)
    (slots : Point → List ℕ) (l r l₀ : ℕ) (pre : List Cell) (pivot : Cell) (post : List Cell)
    (R U : Finset Point) (sd d : Bool) (src : Entry) (u : Local) (i j : ℕ)
    (w t v : Local) (x' y' : Site) (ans out : CallResult Cache)
    (A B : List Cell) (dst : Entry) : Prop where
  before : Active D h x y F slots l r l₀ (pre++pivot::post) R U sd d
  entry : src.heap=x.heap
  argument : src.reg 0=.ptr (D.base pivot.point)
  fetch : (fetchSlots.code 0).Runs src (u.extend (saved i j)) 6 src.size
  prefix_run : locateAndErase.Runs src (prepared w i j) 50 src.size
  removed : Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out
  keep : (saveHead.code 0).Runs ((resume t j).extend (fun _ : Fin 1 => .ptr i))
    ((nextEntry t j).extend (held j (t.reg 0))) 1 t.size
  passed : Passed (x.movedTo w.heap) (y.movedTo w.heap) (x'.movedTo v.heap) y' A B
  posted : Restored D (restricted h w.heap) (x'.movedTo v.heap) y' slots
    (newlyVisible (leafPoints (pre++pivot::post)∪R) (leafPoints (pre++post)∪R))
    (newlyVisible (leafPoints (pre++pivot::post)∪R∪U) (leafPoints (pre++post)∪R∪U))
    (t.reg 0) (v.reg 0) A B F l r (v.extend (held j (t.reg 0))) dst
  ready : Active D (restricted h w.heap) (x'.movedTo dst.heap) (y'.movedTo dst.heap) F
    (added (added slots A) B) l r l₀ (pre++post) R U sd d
  peak : throughPeak src x y x' y' w t v i j ans out≤
    src.size+(combined cap_+1)*room x y (eraseAt sd pivot.point)

local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst

theorem Active.run (ok : active_) (entry : src.heap=x.heap) (arg : src.reg 0=.ptr (D.base pivot.point))
    (hit : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    ∃u i j w t v x' y' ans out A B dst,
      Exited D h x y F slots l r l₀ pre pivot post R U sd d src u i j w t v x' y' ans out A B dst := by
  obtain ⟨u,i,j,down,pin,sel,go,heap⟩ := ok.find entry arg hit
  obtain ⟨w,t,v,x',y',ans,out,run⟩ := down.remove sel
  obtain ⟨A,B,dst,frame,post⟩ := run.publish pin ok.index ok.clear ok.cover
  exact ⟨u,i,j,w,t,v,x',y',ans,out,A,B,dst,ok,entry,arg,go,run.erase go heap,
    run,saveHead_runs _ _ _,frame,post,run.again frame post ok,run.fullPeak heap⟩

theorem Exited.result (act : exit_) :
    dst.reg 0=head B ∧ Chain dst.heap 1 B ∧ B.map Cell.point=news_ ∧
    out.output=(news_).map y'.handle ∧ out.output.map (peek dst.heap)=(news_).map some ∧
    (∀q∈x.input.visible,q∈x'.input.visible → x'.handle q=x.handle q) ∧
    (∀q∈y.input.visible,q∈y'.input.visible → y'.handle q=y.handle q) ∧
    throughReturn ans out+equity afterX_ afterY_≤equity x y+
      (rate (Port.revised Books.rate)+111)*(1+(news_).length) := by
  obtain ⟨_,fr,_,post,_⟩ := act.posted.change
  rw [act.posted.before.state.pair.same] at fr
  have output := (act.posted.before.upper.afterBatch fr).afterBatch post
  refine ⟨act.posted.result.trans output.head_,output.chain,output.data,act.removed.calls.report,
    act.removed.decode act.posted,act.removed.calls.lower.public.2.2.2,
    act.removed.calls.upper.public.2.2.2,?_⟩
  have pay := act.removed.fullCharge dst.heap
  rw [act.removed.calls.report,List.length_map] at pay
  exact pay

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

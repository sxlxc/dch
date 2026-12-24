module

public import DCH.JoinDelete.ExtractorRouteDescent
import Mathlib.Tactic

/-! Run the leaf splice and both replacements. The clock includes the four sequencing instructions, and the two incoming locators are caller arguments. -/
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

structure Removed (D : Physical.Directory) (h : Storage) (x y : Site)
    (u : Local) (l₀ : ℕ) (pre : List Cell) (pivot : Cell) (post : List Cell)
    (R U : Finset Point) (sd d : Bool) (i j : ℕ)
    (w t v : Local) (x' y' : Site) (ans out : CallResult Cache) : Prop where
  descent : Descent D h x y u l₀ pre pivot post R U sd d
  slots : Selected h x y pivot.point i j
  splice : (Promote.program.bank 2).Runs (u.extend (saved i j)) (w.extend (saved i j)) 39 u.size
  size : w.size+1=u.size
  leaf : Promote.Leaf D w.heap l₀ (pre++post)
  rows : ∀a∉l₀::(pre++pivot::post).map Cell.addr,w.heap.lookup a=u.heap.lookup a
  preserve : Preserved h x.heap w.heap
  enter_ : (enter.code 0).Runs (w.extend (saved i j)) (prepared w i j) 3 w.size
  registers : Store.base (R:=11) (K:=1) (prepared w i j)=
    (args w i j).extend (fun _ : Fin 1 => .ptr j)
  calls : Ascended D (leafPoints (pre++pivot::post)) (leafPoints (pre++post)) R U
    (x.movedTo w.heap) (y.movedTo w.heap) (eraseAt sd pivot.point) d
    (args w i j) i j t v x' y' ans out

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

theorem Descent.remove (start : down_) (selected : Selected h x y pivot.point i j) :
    ∃w t v x' y' ans out,Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out := by
  obtain ⟨w,go,size,leaf,rows,fixed,opened⟩ := leaf_edit start.open_ start.entry start.leaf start.inside
    start.base start.root i j
  obtain ⟨enter_,regs,slot,head_,heap⟩ := enter_runs w i j
  have same : Preserved h y.heap w.heap := by rw [←start.open_.pair.same];exact fixed
  have pkt : Packet D (x.movedTo w.heap).frame [] .nil := ⟨[],rfl,True.intro,rfl,by simp⟩
  obtain ⟨t,v,x',y',ans,out,calls⟩ := ascend opened.pair (start.after (fun _ => true) w.heap)
    opened.first opened.second pkt (by simp [eraseAt])
    (fixed.slot selected.first selected.off) (same.slot selected.second selected.away)
    selected.held slot head_ heap
  exact ⟨w,t,v,x',y',ans,out,start,selected,go,size,leaf,rows,fixed,enter_,regs,calls⟩

def spent (ans out : CallResult Cache) := 39+1+3+1+ans.time+1+3+1+out.time

theorem Removed.charge (run : removed_) :
    spent ans out+potential (x'.movedTo v.heap) y'≤
      potential x y+(rate (Port.revised Books.rate)+46)*(1+out.output.length) := by
  have pay : ans.time+3+out.time+potential (x'.movedTo v.heap) y'≤
      potential x y+rate (Port.revised Books.rate)*(1+out.output.length) :=
    charged (x:=x.movedTo w.heap) (y:=y.movedTo w.heap) (e:=eraseAt sd pivot.point) (d:=d) run.calls.lower run.calls.upper
  rw [spent,Nat.add_mul]
  omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

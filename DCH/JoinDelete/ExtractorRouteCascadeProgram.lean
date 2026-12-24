module

public import DCH.JoinDelete.ExtractorRouteCascadeDrain
import Mathlib.Tactic

/-! Charge each address stack, dispatch and the final reversal in one execution relation. -/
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
variable {g : Route} {cur last mid : Cursor} {live : Point → Bool} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

def Cursor.room (s : Cursor) := max s.peak s.capacity

/-- The caller traverses the reversed accumulator once, reusing the
list nodes to return the base addresses in increasing order. -/
def reverseCost (n : ℕ) := 6*n+3

def Route.Execute (g : Route) (live : Point → Bool) (cur : Cursor) (p : Point) (last : Cursor)
    (reply : List ℕ) (cost alloc : ℕ) :=
  ∃mid cells acc steps n,
    g.call live cur p mid cells ∧ mid.peak≤cur.room ∧ PacketAt mid cells ∧
    Drain g (markBit live p) cur.room mid (cells.map Cell.base) [] last acc steps n ∧
    reply=acc.reverse ∧ cost=mid.work-cur.work+stageCost cells.length+steps+reverseCost acc.length ∧
    alloc=cells.length+n

local notation "live_" => (markBit live p)
local notation "running_" => CleanRun (g.purgeStep live_) live_ mid (cells.map Cell.point)
  [] last L.reverse visits deaths generated

theorem Route.compile (ok : g.Valid live cur) (clean : CleanTop (g.store cur) live)
    (call : g.call live cur p mid cells) (run : running_) :
    g.Execute live cur p last (L.map g.dir.base)
      (last.work-cur.work+24*(L.length+deaths)+10) (L.length+deaths) ∧
    last.room≤cur.room := by
  obtain ⟨next,hd,chain,inside,_⟩ := call.packet ok clean
  obtain ⟨_,cap,space,mono⟩ := call.budget ok
  have within : g.inside (cells.map Cell.point) := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    exact (inside _ hc).2
  have ready := (Route.scanned run next within).1
  obtain ⟨s,h,w,compiled⟩ := ready.drain (cap.trans (le_max_right ..)) space
  have exec := compiled _ _ _ _ _ (.done s)
  have eq : cells.map Cell.base=(cells.map Cell.point).map g.dir.base := by
    rw [List.map_map];exact List.map_congr_left fun c hc => (inside _ hc).1
  rw [List.append_nil,←eq] at exec
  obtain ⟨len,total⟩ := run.counts
  rw [List.length_map] at len
  rw [List.length_reverse,List.length_nil] at total
  refine ⟨⟨_,_,_,_,_,call,space,⟨hd,chain⟩,exec,by simp,?_,by omega⟩,max_le h s⟩
  rw [stageCost,reverseCost,List.length_map,List.length_reverse]
  omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

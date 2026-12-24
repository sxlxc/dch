module

public import DCH.JoinDelete.ExtractorRouteOccupancy
import Mathlib.Tactic

/-! Calls during the root cleanup of Section 3.2, with a stable base locator for every point. -/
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

/-- The unchanged parts of one route to the root. -/
structure Route where
  dir : Physical.Directory
  domain : Finset Point
  low : ℕ
  high : ℕ
  leaf : ℕ
  right : Finset Point
  other : Finset Point
  side : Bool
  parentSide : Bool

/-- State passed between recursive root removals. The counters record
the instructions and maximum space of the nested dispatch calls. -/
structure Cursor where
  client : Storage
  lower : Site
  upper : Site
  slots : Point → List ℕ
  cells : List Cell
  mem : Entry
  work : ℕ
  peak : ℕ

def Route.store (g : Route) (s : Cursor) := leafPoints s.cells ∪ g.right ∪ g.other
def Cursor.reserve (s : Cursor) := equity s.lower s.upper
def Cursor.capacity (s : Cursor) := s.mem.size+allowance s.lower s.upper
def Cursor.args (s : Cursor) (a : ℕ) := s.mem.put 0 (.ptr a)
def Route.Valid (g : Route) (live : Point → Bool) (s : Cursor) :=
  Signalled g.dir s.client s.lower s.upper g.domain s.slots g.low g.high g.leaf s.cells
    g.right g.other g.side g.parentSide live ∧ s.mem.heap=s.lower.heap

/-- A call starts with the base address, even when the record is already
marked. The list decomposition witnesses which splice the machine performed. -/
def Route.call (g : Route) (live : Point → Bool) (s : Cursor) (p : Point)
    (t : Cursor) (cells : List Cell) : Prop :=
  ∃a pivot b fee peak, s.cells=a++pivot::b ∧ pivot.point=p ∧
    Dispatch g.dir s.client s.lower s.upper g.domain s.slots g.low g.high g.leaf
      a pivot b g.right g.other g.side g.parentSide live (s.args (g.dir.base p))
      t.client t.lower t.upper t.slots t.cells t.mem cells fee peak ∧
    t.work=s.work+fee ∧ t.peak=max s.peak peak

variable {g : Route} {cur last : Cursor} {live : Point → Bool}
theorem Route.start (ok : g.Valid live cur) (here : p∈leafPoints cur.cells) :
    ∃last cells,g.call live cur p last cells := by
  obtain ⟨pivot,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp here)
  obtain ⟨pre,post,split⟩ := List.append_of_mem hc
  have old := ok.1
  rw [split] at old
  obtain ⟨h,x,y,slots,ys,t,B,cost,peak,step⟩ := old.dispatch
    (src:=cur.args (g.dir.base pivot.point)) ok.2 (by simp [Cursor.args,Store.put])
  exact ⟨⟨h,x,y,slots,ys,t,cur.work+cost,max cur.peak peak⟩,B,pre,pivot,post,cost,peak,
    split,rfl,step,rfl,rfl⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

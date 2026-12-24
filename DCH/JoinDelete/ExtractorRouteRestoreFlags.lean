module

public import DCH.JoinDelete.ExtractorRouteWalkFlags
import Mathlib.Tactic

/-! Apply base preservation to both walks in the existing publication trace. -/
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


open LocatorStack (Stack BatchFrame After region)
open ExtractorInstall (PointsAt)
variable {slots : Point → List ℕ} {F : Finset Point} {node : ℕ} {c : Cell}
  {W : Word} {x' y' : Site}

local notation "base_" => (Cell.mk 0 (D.base p) p)

local notation "packet_" => Delivered x y D h L W xs

open Merger.Physical.BridgeCode (Script Atom)
variable {j : ℕ} {src dst : Entry} {lo hi : Word}

variable {M : List Point}
local notation "reports_" => Reports D h x y L M lo hi A B
local notation "slots_" => added (added slots A) B

theorem Reports.restore_flags (reports : reports_) (old : Index D x y slots F)
    (left : ∀p∈L,p∈F) (right : ∀p∈M,p∈F)
    (a : Vacant D slots A) (b : Vacant D slots B)
    (entry : src.heap=x.heap) (arg : src.reg 10=.ptr j)
    (low : src.reg 11=lo) (high : src.reg 0=hi)
    (down : FingerTree.Code.read src.heap j 5=some (.ptr i))
    (child : FingerTree.Code.read src.heap i 2=some (.ptr l))
    (top : FingerTree.Code.read src.heap j 2=some (.ptr r))
    (run : Restored D h x y slots L M lo hi A B F l r src dst) :
    LocatorStack.FlagsKept x.heap dst.heap := by
  have front := retrieve_runs arg low down child top
  have first (q) (hq : q∈A) := old q.point (left _ (reports.lower.data ▸ List.mem_map_of_mem hq))
  obtain ⟨mid,go,_,stop,kept,nxt,fr,post⟩ := reports.lower.walk (src:=switched src l r lo)
    (node:=l) first a entry rfl rfl rfl
  obtain ⟨sl,sr⟩ := reports.lower.loose first
  have pair := reports.state.attach fr sl sr
  have prev_ : Index D (x.movedTo mid.heap) (y.movedTo mid.heap) (added slots A) F :=
    fun q hq => reports.lower.extendIndex first fr post (old _ hq)
  have swap : BatchFrame y.heap mid.heap slots A := by rw [←reports.state.pair.same];exact fr
  have upper := reports.upper.afterBatch swap
  have second (q) (hq : q∈B) :=
    (prev_ q.point (right _ (upper.data ▸ List.mem_map_of_mem hq))).flip pair.pair.same
  have head_ : (swapped mid).reg 0=hi := kept.trans high
  have root_ : (swapped mid).reg 9=.ptr r := nxt
  obtain ⟨final,go',out,_,_,_,fr',post'⟩ := upper.walk (src:=swapped mid) second (b.next reports.separate)
    rfl head_ stop root_
  have lower := reports.lower.walk_flags (src:=switched src l r lo) (node:=l) first a entry rfl rfl rfl go
  have higher := upper.walk_flags (src:=swapped mid) second (b.next reports.separate) rfl head_ stop root_ go'
  rw [LocatorStack.same_end run.run (restoreBoth_runs front go go')]
  intro a v val
  exact (higher a v ((fr.fields a 0 (by decide) (by decide) (by decide)).trans val)).trans (lower a v val)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

module

public import DCH.JoinDelete.ExtractorRouteWalk
import Mathlib.Tactic

/-! Both reports are installed on the actual return heap, including overlapping lists of points. -/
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

structure Restored (D : Physical.Directory) (h : Storage) (x y : Site)
    (slots : Point → List ℕ) (L M : List Point) (lo hi : Word) (A B : List Cell)
    (F : Finset Point) (l r : ℕ) (src dst : Entry) : Prop where
  before : Reports D h x y L M lo hi A B
  heap : src.heap=x.heap
  run : restoreBoth.Runs src dst (32*(L.length+M.length)+55) src.size
  result : dst.reg 0=hi
  change : ∃k,BatchFrame x.heap k slots A ∧ (∀c∈A,After k slots l c) ∧
    BatchFrame k dst.heap (added slots A) B ∧ ∀c∈B,After dst.heap (added slots A) r c
  ready : OpenPair D h (x.movedTo dst.heap) (y.movedTo dst.heap)
  index : Index D (x.movedTo dst.heap) (y.movedTo dst.heap) (added (added slots A) B) F

theorem Reports.restore (reports : reports_) (old : Index D x y slots F)
    (left : ∀p∈L,p∈F) (right : ∀p∈M,p∈F)
    (a : Vacant D slots A) (b : Vacant D slots B)
    (entry : src.heap=x.heap) (arg : src.reg 10=.ptr j)
    (low : src.reg 11=lo) (high : src.reg 0=hi)
    (down : FingerTree.Code.read src.heap j 5=some (.ptr i))
    (child : FingerTree.Code.read src.heap i 2=some (.ptr l))
    (top : FingerTree.Code.read src.heap j 2=some (.ptr r)) :
    ∃dst,Restored D h x y slots L M lo hi A B F l r src dst := by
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
  obtain ⟨dst,go',out,_,_,_,fr',post'⟩ := upper.walk (src:=swapped mid) second (b.next reports.separate)
    rfl head_ stop root_
  obtain ⟨sr',sl'⟩ := upper.loose second
  refine ⟨dst,reports,entry,restoreBoth_runs front go go',out,
    ⟨mid.heap,fr,post,fr',post'⟩,pair.attach fr' sl' sr',?_⟩
  intro q hq
  exact (upper.extendIndex second fr' post' ((prev_ q hq).flip rfl)).flip rfl

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

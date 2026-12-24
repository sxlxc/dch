module

public import DCH.JoinDelete.ExtractorRouteFlags
public import DCH.JoinDelete.LocatorBatchFlags
import Mathlib.Tactic

/-! A returned report can be walked without disturbing any visibility flag on a base record. -/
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

theorem Delivered.batch_flags (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point)
    (fresh : Vacant D slots xs) (entry : u.heap=x.heap)
    (addr : u.reg 0=W) (stop : u.reg 3=.nil) (root : u.reg 9=.ptr node) {t : Local}
    (run : LocatorStack.batch.Runs u t (32*L.length+18) u.size) :
    LocatorStack.FlagsKept x.heap t.heap := by
  have before (c) (hc : c∈xs) : LocatorStack.Before u.heap slots c := by
    rw [entry]
    refine ⟨?_,?_,(Chain.hasPayload post.chain hc).1⟩
    · rw [post.names c hc];exact (ready c hc).stack
    · rw [post.names c hc];exact fresh _ hc
  have start : u.reg 0=nextAt (xs.map Cell.addr) .nil := by
    rw [addr,post.head_];cases xs <;> rfl
  have chain : Links u.heap 1 (xs.map Cell.addr) .nil := by rw [entry];exact chain_fields post.chain
  rw [←entry]
  exact LocatorStack.batch_flags u xs slots .nil node (post.independent ready) before chain
    (by simp) start stop root run

variable {src dst : Entry}

theorem Delivered.walk_flags (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point)
    (fresh : Vacant D slots xs) (entry : src.heap=x.heap)
    (addr : src.reg 0=W) (stop : src.reg 3=.nil) (root : src.reg 9=.ptr node)
    (run : (LocatorStack.batch.bank 2).Runs src dst (32*L.length+18) src.size) :
    LocatorStack.FlagsKept x.heap dst.heap := by
  obtain ⟨t,go,_⟩ := post.batch (u:=Store.base (K:=2) src) ready fresh entry addr stop root
  have result := post.batch_flags ready fresh entry addr stop root go
  have full := LocatorStack.batch.bank_runs (Store.extra (R:=10) (K:=2) src) go
  rw [Store.extend_base] at full
  rw [LocatorStack.same_end run full]
  exact result

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

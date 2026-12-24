module

public import DCH.JoinDelete.ExtractorRouteCursor
import Mathlib.Tactic

/-! A twelve-register routine for the two report walks and the intervening handoff. -/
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

theorem Delivered.walk (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point)
    (fresh : Vacant D slots xs) (entry : src.heap=x.heap)
    (addr : src.reg 0=W) (stop : src.reg 3=.nil) (root : src.reg 9=.ptr node) :
    ∃dst : Entry,(LocatorStack.batch.bank 2).Runs src dst (32*L.length+18) src.size ∧
      dst.reg 0=W ∧ dst.reg 3=.nil ∧ dst.reg 6=src.reg 6 ∧ dst.reg 10=src.reg 10 ∧
      BatchFrame x.heap dst.heap slots xs ∧ ∀c∈xs,After dst.heap slots node c := by
  obtain ⟨t,go,hd,guard_,saved,fr,done_⟩ := post.batch (u:=Store.base (K:=2) src)
    ready fresh entry addr stop root
  have run := LocatorStack.batch.bank_runs (Store.extra (R:=10) (K:=2) src) go
  rw [Store.extend_base] at run
  exact ⟨_,run,hd,guard_,saved,rfl,fr,done_⟩

def advanceHead : Script (10+2) 9 := BridgeCode.ops [.assignment (.copy 6 0),.assignment (.copy 10 9)]

def swapped (s : Entry) := (s.put 0 (s.reg 6)).put 9 (s.reg 10)

theorem advanceHead_runs (src : Entry) :
    (advanceHead.code 0).Runs src (swapped src) 4 src.size := by
  have go : advanceHead.exec src=some (swapped src) := rfl
  exact (advanceHead.sound 0 go).1

def restoreBoth : Routine (10+2) 9 :=
  .seq 0 (retrieve.code 0) (.seq 0 (LocatorStack.batch.bank 2)
    (.seq 0 (advanceHead.code 0) (LocatorStack.batch.bank 2)))

theorem restoreBoth_runs {start mid : Entry} {a b : ℕ}
    (front : (retrieve.code 0).Runs src start 12 src.size)
    (first : (LocatorStack.batch.bank 2).Runs start mid (32*a+18) start.size)
    (second : (LocatorStack.batch.bank 2).Runs (swapped mid) dst (32*b+18) (swapped mid).size) :
    restoreBoth.Runs src dst (32*(a+b)+55) src.size := by
  have sm := front.output_size
  have next := first.output_size
  have go := Routine.seq_runs 0 front (Routine.seq_runs 0 first
    (Routine.seq_runs 0 (advanceHead_runs _) second))
  exact go.mono (by omega) (by change max _ (max _ (max mid.size mid.size))≤_;omega)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

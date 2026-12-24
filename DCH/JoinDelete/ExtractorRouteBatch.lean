module

public import DCH.JoinDelete.ExtractorRouteEnroll
import Mathlib.Tactic

/-! Walk a returned packet to install every new occurrence and retain the next packet. -/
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

theorem Delivered.afterBatch {others : Point → List ℕ}
    (post : packet_) (fr : BatchFrame x.heap k others A) :
    Delivered (x.movedTo k) (y.movedTo k) D h L W xs := by
  refine ⟨?_,post.head_,post.data,post.unique,post.names,?_⟩
  · exact build_chain xs ((chain_fields post.chain).copy
      (fun _ _ => fr.fields _ _ (by decide) (by decide) (by decide)))
      (fun _ hq => fr.payload (Chain.hasPayload post.chain hq))
  · intro q hq
    obtain ⟨slot,free,off⟩ := post.published q hq
    exact ⟨⟨slot.external,(fr.fields _ 3 (by decide) (by decide) (by decide)).trans slot.field⟩,free,off⟩

def Vacant (D : Physical.Directory) (slots : Point → List ℕ) (xs : List Cell) :=
  ∀c∈xs,c.addr∉D.base c.point::slots c.point

theorem Vacant.next (off : Vacant D slots B) (sep : (A.map Cell.addr).Disjoint (B.map Cell.addr)) :
    Vacant D (added slots A) B := by
  intro q hq hit
  unfold added at hit
  split at hit
  · rename_i found
    rcases List.mem_cons.mp hit with same|rest
    · exact off q hq (List.mem_cons.mpr (.inl same))
    rcases List.mem_cons.mp rest with same|old
    · apply sep _ (List.mem_map_of_mem hq)
      rw [same];exact List.mem_map_of_mem (Classical.choose_spec found).1
    exact off q hq (.tail _ old)
  · exact off q hq hit

theorem Delivered.batch (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point)
    (fresh : Vacant D slots xs) (entry : u.heap=x.heap)
    (addr : u.reg 0=W) (stop : u.reg 3=.nil) (root : u.reg 9=.ptr node) :
    ∃t : Local, LocatorStack.batch.Runs u t (32*L.length+18) u.size ∧
      t.reg 0=W ∧ t.reg 3=.nil ∧ t.reg 6=u.reg 6 ∧
      BatchFrame x.heap t.heap slots xs ∧ ∀c∈xs,After t.heap slots node c := by
  have before (c) (hc : c∈xs) : LocatorStack.Before u.heap slots c := by
    rw [entry]
    refine ⟨?_,?_,(Chain.hasPayload post.chain hc).1⟩
    · rw [post.names c hc];exact (ready c hc).stack
    · rw [post.names c hc];exact fresh _ hc
  have start : u.reg 0=nextAt (xs.map Cell.addr) .nil := by
    rw [addr,post.head_];cases xs <;> rfl
  have chain : Links u.heap 1 (xs.map Cell.addr) .nil := by rw [entry];exact chain_fields post.chain
  obtain ⟨t,go,hd,guard_,saved,_,fr,done_⟩ := LocatorStack.batch_runs u xs slots .nil node
    (post.independent ready) before chain (by simp) start stop root
  rw [entry] at fr
  rw [←post.data,List.length_map]
  exact ⟨t,go,hd.trans addr,guard_,saved,fr,done_⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

module

public import DCH.JoinDelete.ExtractorRouteRenew
import Mathlib.Tactic

/-! The lower report remains a linked packet throughout the upper replacement. -/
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

variable {ans out : CallResult Cache} {x' y' : Site} {j : ℕ} {v : Local}
local notation "call_" => Step D x e u t i x' ans


theorem Step.frame (call : call_) : Extends x.frame x'.heap := by
  obtain ⟨_,_,_,act,rfl⟩ := call
  exact (frame_step act).1

variable {arg : Word}

theorem Delivered.reduce (post : Delivered x y D k L arg xs) (sub : h.keys⊆k.keys) :
    Delivered x y D h L arg xs := by
  refine ⟨post.chain,post.head_,post.data,post.unique,post.names,?_⟩
  intro q hq
  obtain ⟨slot,off,free⟩ := post.published q hq
  exact ⟨slot,off,fun hit => free (sub hit)⟩

theorem Delivered.lift (post : Delivered y x D h L arg xs) (ok : Pair D x y)
    (step : Step D x e u t i x' ans) (roots : ∀p∈L,D.base p≠x.dir) :
    Delivered (y.movedTo t.heap) x' D h L arg xs ∧ (xs.map Cell.addr).toFinset⊆x.frame.keys := by
  have chain : Chain x.heap 1 xs := ok.same.symm ▸ post.chain
  have free (j) (hj : j∈xs.map Cell.addr) : x.free j := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    exact (post.published _ hq).2.1
  have base (q) (hq : q∈xs) : q.base≠x.dir := by
    rw [post.names _ hq]
    exact roots _ (post.data ▸ List.mem_map_of_mem hq)
  have packet : Chain x.frame 1 xs := ok.left.packet_rows chain free base
  rw [step.valid.2.2.2]
  refine ⟨⟨?_,post.head_,post.data,post.unique,post.names,?_⟩,?_⟩
  · exact step.frame.chain packet
  · intro q hq
    obtain ⟨pub,off,away⟩ := post.published q hq
    obtain ⟨slot,kept⟩ := step.stable.other ok.same pub off
    exact ⟨slot,kept,away⟩
  · intro j hj
    exact packet.live j (List.mem_toFinset.mp hj)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

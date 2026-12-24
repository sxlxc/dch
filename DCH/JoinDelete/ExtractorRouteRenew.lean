module

public import DCH.JoinDelete.ExtractorRouteDelivery
import Mathlib.Tactic

/-! A replacement restores both open sites and the protected caller domain. -/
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


theorem OpenPair.flip (open_ : OpenPair D h x y) : OpenPair D h y x :=
  ⟨open_.pair.flip,open_.right,open_.left,open_.second,open_.first⟩

theorem OpenPair.narrow (open_ : OpenPair D h x y) (sub : k.keys⊆h.keys) :
    OpenPair D k x y := by
  have one {a b : Site} (old : Spared h a b) : Spared k a b := by
    refine ⟨fun _ hq => old.1 _ (sub hq),?_⟩
    intro q hq
    obtain ⟨j,slot,free,away⟩ := old.2 q hq
    exact ⟨j,slot,free,fun mem => away (sub mem)⟩
  exact ⟨open_.pair,one open_.left,one open_.right,open_.first,open_.second⟩

theorem Step.renew (call : call_) (open_ : OpenPair D h x y) (live : Held h x)
    (roots : ∀p∈e.packet,D.base p≠y.dir) :
    OpenPair D h x' (y.movedTo t.heap) ∧ Held h x' := by
  have rel := call.valid.2.2.2
  have pair : Pair D x' (y.movedTo t.heap) := by
    obtain ⟨_,_,_,act,rfl⟩ := call
    rw [act.executed.output]
    exact together act open_.pair roots
  have frame : h.keys⊆x.frame.keys := fun _ hj =>
    caller_keys.mpr ⟨live hj,open_.left.1 _ hj⟩
  refine ⟨⟨pair,⟨fun j hj => (call.stable.kept j (live hj) (open_.left.1 _ hj)).2,?_⟩,
    ⟨open_.right.1,?_⟩,call.self open_.first,open_.second⟩,
    fun _ hj => call.stable.live (live hj) (open_.left.1 _ hj)⟩
  · intro p hp
    by_cases seen : p∈x.input.visible
    · obtain ⟨j,slot,free,off⟩ := open_.left.2 p seen
      exact ⟨j,call.survivor seen slot,free,off⟩
    have news : p∈e.output x.input := List.mem_filter.mpr
      ⟨by rw [←call.valid.2.2.1];exact hp,decide_eq_true seen⟩
    obtain ⟨xs,packet⟩ := call.delivery open_.pair
    rw [←packet.data] at news
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp news
    obtain ⟨slot,free,off⟩ := packet.published q hq
    exact ⟨q.addr,slot,free,fun hit => off (frame hit)⟩
  · intro p hp
    obtain ⟨j,slot,off,away⟩ := open_.right.2 p hp
    obtain ⟨saved,free⟩ := call.stable.other open_.pair.same slot off
    rw [rel]
    exact ⟨j,saved,free,away⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

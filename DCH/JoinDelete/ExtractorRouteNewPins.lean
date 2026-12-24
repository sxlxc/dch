module

public import DCH.JoinDelete.ExtractorRouteRise
import Mathlib.Tactic

/-! All freshly attached occurrences carry physical ownership and handle fields. -/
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

variable {M : List Point} {slots : Point → List ℕ} {final_ : Storage}
open LocatorStack (After BatchFrame)

theorem added_pair
    (one : PublishedAt h x y A) (two : PublishedAt h y x B)
    (sep : (A.map Cell.addr).Disjoint (B.map Cell.addr)) (same : x.heap=y.heap)
    (a : A.map Cell.point=L) (b : B.map Cell.point=M)
    (na : (A.map Cell.point).Nodup) (nb : (B.map Cell.point).Nodup)
    (fr : BatchFrame x.heap k slots A) (low : ∀c∈A,After k slots l c)
    (post : BatchFrame k final_ (added slots A) B)
    (high : ∀c∈B,After final_ (added slots A) r c) :
    Added h (x.movedTo final_) l A L ∧ Added h (y.movedTo final_) r B M := by
  have keep (i) : FingerTree.Code.read final_ i 3=FingerTree.Code.read x.heap i 3 :=
    (post.fields _ _ (by decide) (by decide) (by decide)).trans
      (fr.fields _ _ (by decide) (by decide) (by decide))
  refine ⟨⟨a,na,?_⟩,⟨b,nb,?_⟩⟩
  · intro q hq
    obtain ⟨slot,_,off⟩ := one q hq
    exact ⟨⟨slot.external,(keep _).trans slot.field⟩,
      (post.owner _ (sep (List.mem_map_of_mem hq))).trans (low q hq).owner,off⟩
  · intro q hq
    obtain ⟨slot,_,off⟩ := two q hq
    have next := keep q.addr
    rw [same] at next
    exact ⟨⟨slot.external,next.trans slot.field⟩,(high q hq).owner,off⟩

variable {S R U F : Finset Point} {m n : Mem} {lo hi : Word} {src dst : Entry}

theorem Attached.addedPath (act : Attached D h x y n l r (S∪R) U A B slots m) :
    OnPath h (x.movedTo m.heap) (y.movedTo m.heap) l r (added (added slots A) B) S R U := by
  obtain ⟨k,fr,low,post⟩ := act.changed
  rw [←act.setup.heap] at fr
  obtain ⟨a,b⟩ := added_pair act.setup.newA act.setup.newB act.setup.separate
    act.setup.opened.pair.same act.setup.left.points act.setup.right.points
    (JoinFork.points_nodup act.setup.left) (JoinFork.points_nodup act.setup.right)
    fr low post act.published
  exact OnPath.start a b slots

theorem Restored.addedPair (done_ : Restored D h x y slots L M lo hi A B F l r src dst) :
    Added h (x.movedTo dst.heap) l A L ∧ Added h (y.movedTo dst.heap) r B M := by
  obtain ⟨_,fr,low,post,high⟩ := done_.change
  have a := done_.before.lower
  have b := done_.before.upper
  exact added_pair a.published b.published done_.before.separate done_.before.state.pair.same
    a.data b.data a.unique b.unique fr low post high

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

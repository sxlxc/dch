module

public import DCH.JoinDelete.ExtractorRouteLift
import Mathlib.Tactic

/-! The two actual result packets on the same final heap occupy disjoint sets of rows. -/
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


variable {S T R U : Finset Point}
local notation "rise_" => Ascended D S T R U x y e d u i j t v x' y' ans out
local notation "lower_" => newlyVisible (S∪R) (T∪R)
local notation "higher_" => newlyVisible (S∪R∪U) (T∪R∪U)


def SharedAt (x y : Site) (i : ℕ) := i∈x.heap.keys ∧ x.free i ∧ y.free i

structure Passed (x y x' y' : Site) (A B : List Cell) : Prop where
  rows : ∀i,SharedAt x y i →
    SharedAt x' y' i ∧ x'.heap.lookup i=x.heap.lookup i ∧
      i∉A.map Cell.addr ∧ i∉B.map Cell.addr

theorem Passed.still (fr : Passed x y x' y' A B) (hi : SharedAt x y i) (f) :
    FingerTree.Code.read x'.heap i f=FingerTree.Code.read x.heap i f := by
  unfold FingerTree.Code.read;rw [(fr.rows i hi).2.1]

structure Reports (D : Physical.Directory) (h : Storage) (x y : Site)
    (L M : List Point) (lo hi : Word) (A B : List Cell) : Prop where
  state : OpenPair D h x y
  live : Held h x
  lower : Delivered x y D h L lo A
  upper : Delivered y x D h M hi B
  separate : (A.map Cell.addr).Disjoint (B.map Cell.addr)

theorem Ascended.reports (calls : rise_) {active : Point → Bool}
    (g : Ascend active S T R U x y e d) (old : OpenPair D h x y) (live : Held h x)
    (roots : ∀p∈e.packet,D.base p≠y.dir) :
    ∃A B,Reports D h (x'.movedTo v.heap) y' lower_ higher_ (t.reg 0) (v.reg 0) A B ∧
      Passed x y (x'.movedTo v.heap) y' A B := by
  have lowName : e.output x.input=lower_ := g.child.2.2.2
  have hiName : (parent x e d t).output (y.movedTo t.heap).input=higher_ := g.upper.2.2.2
  obtain ⟨mid,held⟩ := calls.lower.renew old live roots
  have live' : Held h (y.movedTo t.heap) := by
    unfold Held;rw [←mid.pair.same];exact held
  have newBase := news_roots e old.first (by
    obtain ⟨_,_,_,act,_⟩ := calls.lower
    exact input_roots (x:=x) act)
  have dir_eq : x.dir=x'.dir := by obtain ⟨_,_,_,_,rfl⟩ := calls.lower;rfl
  rw [dir_eq] at newBase
  obtain ⟨end_,last⟩ := calls.upper.renew mid.flip live' newBase
  obtain ⟨A,pkt⟩ := calls.lower.delivery old.pair
  have low : Delivered x' (y.movedTo t.heap) D h (e.output x.input) (t.reg 0) A := by
    rw [calls.lower.valid.2.2.2]
    exact pkt.reduce (fun _ hj => caller_keys.mpr ⟨live hj,old.left.1 _ hj⟩)
  obtain ⟨a,apart⟩ := low.lift mid.pair.flip calls.upper (news_roots e old.pair.leftBases roots)
  obtain ⟨B,b⟩ := calls.upper.delivery mid.pair.flip
  rw [lowName] at a
  rw [hiName,←calls.upper.valid.2.2.2] at b
  refine ⟨A,B,⟨end_.flip,?_,a,b.reduce (fun _ hj =>
    caller_keys.mpr ⟨live' hj,mid.right.1 _ hj⟩),?_⟩,?_⟩
  · unfold Held;rw [←end_.pair.same];exact last
  · intro q left right
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp right
    exact (b.published _ hc).2.2 (apart (List.mem_toFinset.mpr left))

  · constructor
    intro j old_
    obtain ⟨hit,free,other⟩ := old_
    have spare : j∈x.frame.keys := caller_keys.mpr ⟨hit,free⟩
    obtain ⟨same,free'⟩ := calls.lower.stable.kept _ hit free
    have exists_ : j∈t.heap.keys := by
      rw [calls.lower.valid.2.2.2]
      exact calls.lower.stable.live hit free
    have spare' : j∈(y.movedTo t.heap).frame.keys := caller_keys.mpr ⟨exists_,other⟩
    obtain ⟨last_,other'⟩ := calls.upper.stable.kept _ exists_ other
    have top : v.heap.lookup j=t.heap.lookup j := by rw [calls.upper.valid.2.2.2];exact last_
    refine ⟨⟨?_,free',other'⟩,top.trans ?_,?_,?_⟩
    · change j∈v.heap.keys
      rw [calls.upper.valid.2.2.2]
      exact calls.upper.stable.live exists_ other
    · rw [calls.lower.valid.2.2.2];exact same
    · intro mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      exact (pkt.published q hq).2.2 spare
    · intro mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      exact (b.published q hq).2.2 spare'

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

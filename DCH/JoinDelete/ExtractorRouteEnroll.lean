module

public import DCH.JoinDelete.ExtractorRouteIndex
import Mathlib.Tactic

/-! A single publication extends exactly the named stacks and preserves all other stacks. -/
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

theorem Delivered.identified (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point) (hc : c∈xs)
    (mem : i∈region slots c) : PointsAt x.heap i c.point := by
  rcases List.mem_cons.mp mem with rfl|mem
  · exact .inl ⟨c,rfl,rfl,Chain.hasPayload post.chain hc⟩
  rw [post.names _ hc] at mem
  exact (ready _ hc).tag mem

theorem Delivered.independent (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point) :
    LocatorStack.Independent slots xs := by
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp post.unique)
  intro c q hc hq ne i left right
  exact ne ((post.identified ready hc left).unique (post.identified ready hq right))

theorem Delivered.loose (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point) : Loose x slots xs ∧ Loose y slots xs := by
  have pair (q) (hq : q∈xs) j (mem : j∈region slots q) : x.free j ∧ y.free j := by
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨(post.published q hq).1.external,(post.published q hq).2.1⟩
    rw [post.names q hq] at mem
    exact ((ready q hq).free j mem).2
  exact ⟨fun _ hq _ mem => (pair _ hq _ mem).1,fun _ hq _ mem => (pair _ hq _ mem).2⟩

theorem Delivered.extendIndex (post : packet_) (ready : ∀c∈xs,Indexed D x y slots c.point) (fr : BatchFrame x.heap k slots xs)
    (published : ∀c∈xs,After k slots node c) (prior : Indexed D x y slots p) :
    Indexed D (x.movedTo k) (y.movedTo k) (added slots xs) p := by
  have base : Base k base_ := by
    obtain ⟨row,lk,a,b⟩ := prior.base
    have x0 : FingerTree.Code.read x.heap (D.base p) 0=some (.scalar p.1) := by
      simp [FingerTree.Code.read,show x.heap.lookup (D.base p)=some row from lk,show row 0=.scalar p.1 from a]
    have y0 : FingerTree.Code.read x.heap (D.base p) 1=some (.scalar p.2) := by
      simp [FingerTree.Code.read,show x.heap.lookup (D.base p)=some row from lk,show row 1=.scalar p.2 from b]
    obtain ⟨r,lookup_,fx⟩ := fetch ((fr.fields _ _ (by decide) (by decide) (by decide)).trans x0)
    exact ⟨r,lookup_,fx,by simpa [FingerTree.Code.read,lookup_] using
      (fr.fields _ _ (by decide) (by decide) (by decide)).trans y0⟩
  have old (j) (hj : j∈D.base p::slots p) : SharedAt (x.movedTo k) (y.movedTo k) j :=
    ⟨by change j∈k.keys;rw [fr.keys];exact (prior.free j hj).1,(prior.free j hj).2⟩
  suffices Stack k (D.base p) (added slots xs p) ∧
      ∀j∈D.base p::added slots xs p,SharedAt (x.movedTo k) (y.movedTo k) j from
    ⟨base,this.1,this.2⟩
  unfold added
  split
  · rename_i seen
    obtain ⟨hc,eq⟩ := Classical.choose_spec seen
    generalize Classical.choose seen=c at *
    have st := (published c hc).stack
    rw [post.names c hc,eq] at st
    refine ⟨st,?_⟩
    intro j hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact old _ List.mem_cons_self
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨JoinFork.stack_live st _ (.tail _ List.mem_cons_self),
        (post.published c hc).1.external,(post.published c hc).2.1⟩
    exact old _ (.tail _ hit)
  · rename_i miss
    refine ⟨prior.stack.transport ?_,old⟩
    intro j hj
    exact fr.outside _ fun q hq clash =>
      miss ⟨q,hq,(post.identified ready hq clash).unique (prior.tag hj)⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

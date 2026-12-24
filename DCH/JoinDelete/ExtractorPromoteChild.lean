module

public import DCH.JoinDelete.ExtractorPromoteLeaf
import Mathlib.Tactic

/-! Each point deleted during extraction consumes one leaf occurrence. The same protected caller rows and the same coordinate records survive the entire sequence. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

namespace Promote
open Merger.Physical.BridgeCode (Script Atom)
open ExtractorMove (View)
variable {node owner cap root : ℕ} {xs pre post outer : List Cell} {x : Cell} {m : Local}
  {live : Point → Bool} {X : Finset Point} {a b : TraversalState Cache} {k : Storage}

variable {initial : Storage} {allRows : List Cell}

structure Rep (D : Physical.Directory) (initial : Storage) (node : ℕ) (allRows : List Cell)
    (h : Storage) (a : TraversalState Cache) : Prop where
  contents : ∃xs, a.tree=.leaf (xs.map Cell.point) ∧ Leaf D h node xs ∧ xs⊆allRows ∧
    h.keys.card+allRows.length=initial.keys.card+xs.length ∧
    ∀q∈xs,∀f,f≠1 → f≠2 → f≠8 → FingerTree.Code.read h q.addr f=FingerTree.Code.read initial q.addr f
  header : FingerTree.Code.read h node 0=FingerTree.Code.read initial node 0
  frame : ∀i∉node::allRows.map Cell.addr,h.lookup i=initial.lookup i
  shared : ∀c,Base initial c → h.lookup c.base=initial.lookup c.base

theorem Rep.initial_leaf (leaf : Leaf D h node xs) (time units : ℕ) :
    Rep D h node xs h ⟨.leaf (xs.map Cell.point),time,units⟩ :=
  ⟨⟨xs,rfl,leaf,List.Subset.refl _,rfl,fun _ _ _ _ _ _ => rfl⟩,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem view_copy (before : View h outer X owner)
    (kept : ∀i∈outer.map Cell.addr,k.lookup i=h.lookup i)
    (bases : ∀q,Base h q → k.lookup q.base=h.lookup q.base) :
    View k outer X owner := by
  refine ⟨build_chain outer ((chain_fields before.chain).copy ?_) ?_,?_⟩
  · intro i hi
    simp [FingerTree.Code.read,kept i hi]
  · intro c hc
    obtain ⟨edge,data⟩ := Chain.hasPayload before.chain hc
    refine ⟨?_,?_⟩
    · simpa only [FingerTree.Code.read,kept c.addr (List.mem_map_of_mem hc)] using edge
    · unfold Base;rw [bases c data];exact data
  · intro c hc
    rw [bases c (Chain.hasPayload before.chain hc).2]
    exact before.owns c hc

theorem metered (spent : TraversalState Cache → ℕ)
    (tick : ∀a b : TraversalState Cache,b.mergerTime=a.mergerTime → b.mergerUnits=a.mergerUnits+1 →
      spent a+39≤spent b) (live : Point → Bool) (cap : ℕ)
    (bases : ∀c∈outer,c.base=D.base c.point)
    (apart : (outer.map Cell.addr).Disjoint (node::allRows.map Cell.addr)) :
    ExtractorMove.Child program (CheckedRun.atForm publicOps live .leaf)
      (Rep D initial node allRows) live spent cap node owner X outer := by
  intro m a c hc rep view size vis arg root
  obtain ⟨xs,tree,stored,sub,card,links⟩ := rep.contents
  have own := upperVertices_subset _ (mem_vertexFinset.mp vis)
  rw [TraversalState.store,tree,Node.store] at own
  obtain ⟨x,hx,equal⟩ := List.mem_map.mp (List.mem_toFinset.mp own)
  have at_ : m.reg 0=.ptr x.base := by rw [arg,bases c hc,stored.bases x hx,equal]
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hx
  obtain ⟨n,go,shrink,leaf,frame,base,header,stable⟩ := run stored at_ root
  let b : TraversalState Cache := ⟨.leaf ((pre++post).map Cell.point),a.mergerTime,a.mergerUnits+1⟩
  have keep (i) (hi : i∉node::allRows.map Cell.addr) : n.heap.lookup i=m.heap.lookup i := by
    apply frame
    intro found
    exact hi ((List.mem_cons.mp found).elim (fun eq => List.mem_cons.mpr (.inl eq))
      fun mem => List.mem_cons_of_mem _ (List.map_subset _ sub mem))
  have old : pre.map Cell.point++x.point::post.map Cell.point=
      UpperChain (pre.map Cell.point++x.point::post.map Cell.point).toFinset := by
    simpa using stored.points
  have paid := tick a b rfl rfl
  refine ⟨n,b,[],go.mono ?_ size,?_,⟨⟨pre++post,rfl,leaf,?_,?_,?_⟩,header.trans rep.header,?_,?_⟩,
    view_copy view (fun i hi => keep i (apart hi)) base,?_,?_⟩
  · omega
  · omega
  · intro q hq;apply sub;simp only [List.mem_append,List.mem_cons] at *;tauto
  · simp only [List.length_append,List.length_cons,Store.size] at shrink card ⊢;omega
  · intro q hq f a b c
    exact (stable _ hq f a b c).trans (links q (by simp only [List.mem_append,List.mem_cons] at hq ⊢;tauto) f a b c)
  · exact fun i hi => (keep i hi).trans (rep.frame i hi)
  · intro q hq
    have atBase : Base m.heap q := by unfold Base;rw [rep.shared q hq];exact hq
    exact (base q atBase).trans (rep.shared q hq)
  · apply CheckedRun.finish (t:=b) (u:=b) (xs:=[]) (v:=0) (d:=0) (g:=0)
    · cases a with
      | mk s time units =>
        dsimp only at tree
        subst s
        simpa [b,List.map_append,equal] using
          (PathRun.leaf (ops:=publicOps) (left:=fun _ _ _ _ => False) (right:=fun _ _ _ _ => False)
            (pre.map Cell.point) (post.map Cell.point) x.point time units)
    · exact .nil
    · exact .keep (by simp [Form.Needs])
  · simpa [TraversalState.store,b,tree,Node.store,equal] using (LeafRemove.erase_geometry _ _ _ live old).1

theorem full (live : Point → Bool) (cap : ℕ)
    (bases : ∀c∈outer,c.base=D.base c.point)
    (apart : (outer.map Cell.addr).Disjoint (node::allRows.map Cell.addr)) :
    ExtractorMove.FullChild (program.bank 6) (CheckedRun.atForm publicOps live .leaf)
      (Rep D initial node allRows) live ForkPath.clock 24 cap node owner X outer := by
  intro m a c hc rep view size vis arg root keep
  obtain ⟨n,b,L,run,more⟩ := (metered ForkPath.clock (by intro a b eq step; simp only [ForkPath.clock,unitCost,eq,step,Nat.mul_add];omega) live cap bases apart).full m a c hc rep view size vis arg root keep
  exact ⟨n,b,L,run.mono (by omega) le_rfl,more⟩

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate

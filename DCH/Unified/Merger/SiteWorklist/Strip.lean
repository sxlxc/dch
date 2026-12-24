module

public import DCH.Unified.Merger.SiteWorklist.RayScan
public import DCH.Unified.Merger.SiteWorklist.Rules
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open PerturbCmp SymbolicApply
open Splitter (OpenTreeRep)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)

/-- One interval of the overlay, traversed in either direction. The
incoming inner edge is oriented right to left for testing outer samples. -/
structure Strip where
  pivot : Projection
  incoming : SymShortcut
  outer : List Ray.Vertex
  stop : Word

def field (b : Bool) : Fin 10 := if b then 1 else 0
def finger (b : Bool) : Fin 32 := if b then 25 else 24
def order (b : Bool) (xs : List Item) := if b then xs.reverse else xs

def Strip.Stored (d : Strip) (f : Rows 10) (b : Bool) (x : Item) :=
  d.pivot.Stored f x.payload ∧ Ray.Chain f b d.stop d.outer ∧
  ∃ i row j r, x.payload = .ptr i ∧ f.lookup i = some row ∧
    row 8 = .ptr j ∧ f.lookup j = some r ∧
    r (field b) = Ray.front d.stop d.outer ∧ r (if b then 3 else 2) = d.stop ∧
    MergerReplace.Probe.Line f (r (if b then 5 else 4)) d.incoming

def Strip.rest (d : Strip) := Ray.remainder d.incoming d.outer
def Strip.advance (d : Strip) := d.rest = [] ∧ strictlyAbove d.pivot.point d.pivot.edge
def Strip.paid (d : Strip) := d.outer.length - d.rest.length + 1

variable {s t : Splitter.Mem} {xs : List Item} {p : ℕ} {h f g : Rows 10}
    {d : Strip} {b : Bool} {x : Item}

theorem chain_mono {stop vs} (a : Ray.Chain f b stop vs) (inc : Seed.Contains f g) :
    Ray.Chain g b stop vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨ne,⟨r,i,lk,l,pay,u,k,pt⟩,tail⟩ := a
    exact ⟨ne,⟨r,i,inc _ _ lk,l,pay,u,inc _ _ k,pt⟩,ih tail⟩

theorem Strip.Stored.mono (a : d.Stored f b x) (inc : Seed.Contains f g) :
    d.Stored g b x := by
  obtain ⟨pr,ch,i,r,j,u,ptr,lk,tag,rd,start,stop,line⟩ := a
  exact ⟨pr.mono inc,chain_mono ch inc,i,r,j,u,ptr,inc _ _ lk,tag,inc _ _ rd,start,stop,
    lineAt.mono (l:=some d.incoming) line inc⟩

theorem head {ys : List Item} (tree : OpenTreeRep s xs p h f)
    (ord : order b xs = x::ys) :
    s.reg (finger b) = .ptr x.addr ∧ x ∈ xs := by
  cases b
  · simp only [order,Bool.false_eq_true,ite_false] at ord
    subst xs;exact ⟨tree.left,.head _⟩
  simp only [order,ite_true] at ord
  have e := congrArg List.reverse ord
  simp only [List.reverse_reverse,List.reverse_cons] at e
  subst xs
  exact ⟨by simp [finger,tree.right,lastPtr,List.getLast?_append,FingerTree24Mut.optPtr],by simp⟩

structure Fixed (s t : Splitter.Mem) : Prop where
  heap : t.heap = s.heap
  same : ∀ i : Fin 32, i = 0 ∨ 24 ≤ i.val ∧ i ≠ 29 → t.reg i = s.reg i

theorem Fixed.tree (k : Fixed s t) (a : OpenTreeRep s xs p h f) :
    OpenTreeRep t xs p h f := by
  refine ⟨?_,k.heap.trans a.heap,a.disj,?_,?_,?_,?_,?_⟩
  · rw [k.same 0 (by decide)];exact a.shape
  · exact (k.same _ (by decide)).trans a.left
  · exact (k.same _ (by decide)).trans a.right
  · exact (k.same _ (by decide)).trans a.count
  · exact (k.same _ (by decide)).trans a.null
  exact (k.same _ (by decide)).trans a.unit

theorem front_eq {vs stop} (chain : Ray.Chain f b stop vs) :
    Ray.front stop vs = stop ↔ vs = [] := by
  cases vs with
  | nil => simp [Ray.front]
  | cons => simp [Ray.front,chain.1]

end Inversion

end DCH.Unified.Merger.SiteWorklist

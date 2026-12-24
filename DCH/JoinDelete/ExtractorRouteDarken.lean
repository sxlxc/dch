module

public import DCH.JoinDelete.ExtractorRouteDim
import Mathlib.Tactic

/-! Clear the three old lists while keeping their header pointers and stacks. -/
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

open Paper.Refresh
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

variable {m n : Mem} {thirdRoot : ℕ} {third : List Cell} {visible : Point → Prop}
local notation "all_" => (xs++B++third)

def darkenAll : Routine 16 9 :=
  .seq 0 (dim 12) (.seq 0 (dim 15) (dim 14))

theorem darkenAll_runs (lhs : Thread m.heap l xs)
    (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r) (thirdReg : m.reg 14=.ptr thirdRoot) :
    ∃n,darkenAll.Runs m n (5*(all_).length+35) m.size ∧ Dark m.heap n.heap all_ ∧
      Bits m.heap m.heap n.heap ∧ n.size=m.size ∧
      n.reg 12=.ptr l ∧ n.reg 15=.ptr r ∧ n.reg 14=.ptr thirdRoot := by
  have payload : ∀c∈all_,Base m.heap c := by
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · rcases List.mem_append.mp h with hx|hx
      · exact (Chain.hasPayload lhs.cells hx).2
      exact (Chain.hasPayload rhs.cells hx).2
    exact (Chain.hasPayload last.cells h).2
  obtain ⟨a,one,e,sz,al,ar,at_⟩ := dim_runs 12 leftReg lhs
  have first := e.bits (fun _ hc => (Chain.hasPayload lhs.cells hc).2)
  obtain ⟨b,two,f,tz,bl,br,bt⟩ := dim_runs 15 (ar.trans rightReg) (first.thread rhs)
  have both := e.append f
  have second := both.bits (fun c hc => payload c (List.mem_append_left _ hc))
  obtain ⟨z,three,g,uz,zl,zr,zt⟩ := dim_runs 14 (bt.trans (at_.trans thirdReg)) (second.thread last)
  have effect := both.append g
  have run := Routine.seq_runs 0 one (Routine.seq_runs 0 two three)
  exact ⟨_,run.mono (by simp only [List.length_append];omega) (by omega),effect,
    effect.bits payload,uz.trans (tz.trans sz),zl.trans (bl.trans (al.trans leftReg)),
    zr.trans (br.trans (ar.trans rightReg)),zt.trans (bt.trans (at_.trans thirdReg))⟩

def localVisible (S R U : Finset Point) (q : Point) :=
  q∈UpperChain S ∨ q∈UpperChain R ∨ q∈UpperChain U

theorem CleanTop.union {S : Finset Point} (left : CleanTop S live) (right : CleanTop R live) :
    CleanTop (S∪R) live := by
  intro q hq
  rcases Finset.mem_union.mp (vertices_union_subset S R (mem_vertexFinset.mpr (mem_upperChain.mp hq))) with a|a
  · exact left q (mem_upperChain.mpr (mem_vertexFinset.mp a))
  exact right q (mem_upperChain.mpr (mem_vertexFinset.mp a))

theorem Dark.reset (effect : Dark h k all_) (old : Based D h pool_ slots)
    (leaf : Promote.Leaf D h l xs)
    (right : JoinVisibility.HullList D h R B) (other : JoinVisibility.HullList D h U third)
    (signs : Signals D h pool_ live (localVisible (leafPoints xs) R U)) :
    Signals D k pool_ live (fun _ => False) := by
  have has {p : Point} {S : Finset Point} {ys : List Cell} (ls : JoinVisibility.HullList D h S ys)
      (hit : p∈UpperChain S) : D.base p∈ys.map Cell.base := by
    rw [←ls.points] at hit
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨c,hc,ls.handles _ hc⟩
  refine effect.clear old signs ?_
  intro q _ visible
  simp only [List.map_append,List.mem_append]
  rcases visible with a|a|a
  · exact .inl (.inl (has ⟨leaf.thread.cells,leaf.points,leaf.bases⟩ a))
  · exact .inl (.inr (has right a))
  exact .inr (has other a)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

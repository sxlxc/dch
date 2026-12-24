module

public import DCH.JoinDelete.ExtractorRouteLevels
import Mathlib.Tactic

/-! The old stacks lie in the caller frame. The upper attachment also touches the lower slots, whose freshness follows from the two creation traces. -/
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
variable {slots : Point → List ℕ} {S : Finset Point} {node : ℕ} {c : Cell}

variable {n : Mem} {U : Finset Point}
local notation "levels_" => Levels D h x y n l r S U A B

def Earlier (D : Physical.Directory) (h : Storage) (S U : Finset Point)
    (slots : Point → List ℕ) :=
  ∀q∈S∪U,Stack h (D.base q) (slots q)

theorem Levels.first_stack (setup : levels_) (prior : Earlier D h S U slots)
    (c : Cell) (hc : c∈A) : Stack h c.base (slots c.point) := by
  rw [setup.left.handles c hc]
  apply prior
  exact Finset.mem_union_left _ (upperVertices_subset _ (mem_upperChain.mp
    (setup.left.points ▸ List.mem_map_of_mem hc)))

theorem Levels.second_stack (setup : levels_) (prior : Earlier D h S U slots)
    (c : Cell) (hc : c∈B) : Stack h c.base (slots c.point) := by
  rw [setup.right.handles c hc]
  exact prior _ (upperVertices_subset _ (mem_upperChain.mp
    (setup.right.points ▸ List.mem_map_of_mem hc)))

theorem Levels.new_stack (setup : levels_) (prior : Earlier D h S U slots)
    (fr : BatchFrame n.heap k slots A) (post : ∀c∈A,After k slots l c)
    (c : Cell) (hc : c∈B) : Stack k c.base (added slots A c.point) :=
  updated_stack fr setup.left
    (fun q hq => JoinFork.stack_extend (setup.first_stack prior q hq) setup.old) post
    (JoinFork.stack_extend (setup.second_stack prior c hc) setup.old)
    (Chain.hasPayload setup.right.chain hc).2 (setup.right.handles _ hc)

theorem Levels.where_old (setup : levels_) (prior : Earlier D h S U slots)
    (hc : c∈B) (hi : i∈c.base::added slots A c.point) :
    i∈h.keys ∨ i∈A.map Cell.addr := by
  have old := JoinFork.stack_live (setup.second_stack prior c hc)
  unfold added at hi
  split at hi
  · rename_i yes
    rcases List.mem_cons.mp hi with rfl|rest
    · exact .inl (old _ List.mem_cons_self)
    rcases List.mem_cons.mp rest with rfl|mem
    · exact .inr (List.mem_map_of_mem (Classical.choose_spec yes).1)
    · exact .inl (old _ (.tail _ mem))
  · exact .inl (old _ hi)

theorem Levels.lower_spare (setup : levels_) (prior : Earlier D h S U slots) :
    Loose x slots A ∧ Loose y slots A ∧ ∀c∈A,c.addr∉c.base::slots c.point := by
  have both (q : Cell) (hq : q∈A) (j) (mem : j∈region slots q) : x.free j ∧ y.free j := by
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨(setup.newA q hq).1.external,(setup.newA q hq).2.1⟩
    have hit := JoinFork.stack_live (setup.first_stack prior q hq) j old
    exact ⟨setup.opened.left.1 _ hit,setup.opened.right.1 _ hit⟩
  exact ⟨fun q hq j h => (both q hq j h).1,fun q hq j h => (both q hq j h).2,
    fun q hq old => (setup.newA q hq).2.2 (JoinFork.stack_live (setup.first_stack prior q hq) _ old)⟩

theorem Levels.upper_spare (setup : levels_) (prior : Earlier D h S U slots) :
    Loose x (added slots A) B ∧ Loose y (added slots A) B ∧
    ∀c∈B,c.addr∉c.base::added slots A c.point := by
  have both (q : Cell) (hq : q∈B) (j) (mem : j∈region (added slots A) q) : x.free j ∧ y.free j := by
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨(setup.newB q hq).2.1,(setup.newB q hq).1.external⟩
    rcases setup.where_old prior hq old with hit|hit
    · exact ⟨setup.opened.left.1 _ hit,setup.opened.right.1 _ hit⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    exact ⟨(setup.newA p hp).1.external,(setup.newA p hp).2.1⟩
  refine ⟨fun q hq j h => (both q hq j h).1,fun q hq j h => (both q hq j h).2,?_⟩
  intro q hq old
  exact (setup.where_old prior hq old).elim (setup.newB q hq).2.2
    (fun hit => setup.separate hit (List.mem_map_of_mem hq))

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

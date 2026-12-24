module

public import DCH.JoinDelete.ExtractorRouteCascadeFinish
import Mathlib.Tactic

/-! The addresses copied to the cleanup stack come from the returned physical lists. -/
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
variable {g : Route} {cur last mid : Cursor} {live : Point → Bool} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

theorem Route.call.packet (run : g.call live cur p last cells)
    (ok : g.Valid live cur) (clean : CleanTop (g.store cur) live) :
    g.Valid (markBit live p) last ∧ last.mem.reg 0=head cells ∧ Chain last.mem.heap 1 cells ∧
    (∀c∈cells,c.base=g.dir.base c.point ∧ c.point∈g.domain) ∧
    (g.store last).card≤(g.store cur).card := by
  by_cases seen : p∈UpperChain (g.store cur)
  · obtain ⟨next,step,hd,chain,data,bases⟩ := run.exposed seen
    refine ⟨next,hd,chain,?_,Finset.card_le_card step.subset⟩
    intro c hc
    have hit : c.point∈newlyVisible (g.store cur) (g.store last) := data ▸ List.mem_map_of_mem hc
    exact ⟨bases _ hc,next.1.path.cover (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hit).1))⟩
  obtain ⟨next,rfl,eq⟩ := run.hidden ok clean seen
  refine ⟨next,?_,trivial,by simp,le_of_eq (congrArg Finset.card eq)⟩
  obtain ⟨a,pivot,b,fee,peak,cellsEq,rfl,act,_,_⟩ := run
  have path := ok.1
  unfold Route.store at clean seen
  rw [cellsEq] at path clean seen
  exact (act.result path clean (fun h => False.elim (seen h))).2.1

def Route.inside (g : Route) (ps : List Point) := ∀p∈ps,p∈g.domain

theorem Route.purgeStep.next (step : g.purgeStep live cur p last L) (dead : live p=false) :
    g.Valid live last ∧ g.inside L := by
  obtain ⟨_,head_⟩ := step.2.2
  obtain ⟨valid,_,_,_,rep,_⟩ := head_.1.exposed step.2.1
  have eq : markBit live p=live := by
    funext q
    by_cases e : q=p <;> simp [markBit,e,dead]
  rw [eq] at valid
  refine ⟨valid,?_⟩
  intro q hq
  rw [←head_.2,rep] at hq
  exact valid.1.path.cover (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hq).1))

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

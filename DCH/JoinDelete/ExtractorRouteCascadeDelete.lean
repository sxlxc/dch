module

public import DCH.JoinDelete.ExtractorRouteCascadeCharge
import Mathlib.Tactic

/-! End-to-end ordered report, reusable route and amortized bound including marked descendants of the first raw packet. -/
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

local notation "live_" => (markBit live p)
local notation "running_" => CleanRun (g.purgeStep live_) live_ mid (cells.map Cell.point)
  [] last L.reverse visits deaths generated
local notation "before_" => remainingSet (g.store cur) live
local notation "after_" => remainingSet (g.store last) live_
local notation "reply_" => newlyVisible (before_) (Finset.erase before_ p)

/-- One full deletion of a live point on this route, including all
hidden marks it exposes here. The other subtrees may be nonconvex,
but contain no outstanding marks. The list area can be released after
the caller consumes the ordered report. -/
theorem Route.delete (ok : g.Valid live cur) (clean : CleanTop (g.store cur) live)
    (same : g.localMarks live) (here : p∈leafPoints cur.cells) (alive : live p=true) :
    ∃last cost alloc,
      g.Execute live cur p last ((reply_).map g.dir.base) cost alloc ∧
      g.Valid live_ last ∧ CleanTop (g.store last) live_ ∧ g.localMarks live_ ∧
      remainingSet (g.store last) live_=(before_).erase p ∧
      (remainingSet (g.store last) live_).card+1=(before_).card ∧
      cost+g.balance unit_ live_ last≤g.balance unit_ live cur+(3*unit_+34)*(1+(reply_).length) ∧
      last.room≤cur.room ∧ alloc≤(g.store cur).card := by
  obtain ⟨mid,cells,last,v,d,k,call,run,valid,final_,change⟩ := Route.finish ok clean same here
  obtain ⟨act,space⟩ := Route.compile ok clean call run
  obtain ⟨fee,count⟩ := Route.charge rfl ok clean call run change
  refine ⟨last,_,_,act,valid,final_,same.after ok here,change,?_,fee,space,?_⟩
  · rw [change]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ here),alive⟩)
  have small : (reply_).length≤(g.store last).card := by
    rw [←change]
    refine (List.length_filter_le _ _).trans ?_
    rw [chain_length]
    exact Finset.card_le_card fun q hq =>
      (Finset.mem_filter.mp (upperVertices_subset _ (mem_vertexFinset.mp hq))).1
  omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

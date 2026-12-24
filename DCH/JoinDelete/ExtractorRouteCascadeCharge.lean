module

public import DCH.JoinDelete.ExtractorRouteCascadeProgram
import Mathlib.Tactic

/-! A single hidden-deletion deposit pays for future visits, removals and new report cells. -/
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

def Route.backlog (g : Route) (live : Point → Bool) (s : Cursor) :=
  (g.store s).card-(remainingSet (g.store s) live).card

/-- A hidden deletion deposits the price of processing a marked base
and its share of the returned packets when that base is exposed. -/
def Route.balance (g : Route) (r : ℕ) (live : Point → Bool) (s : Cursor) :=
  s.reserve+(2*r+24)*g.backlog live s

private theorem invoice {r a b c n v d i k u w z h f : ℕ}
    (first : b+w≤a+u+r*(1+i)) (rest : c+z≤b+w+r*(d+n))
    (vis : v=i+n) (total : k+d=0+v)
    (progress : a≤c) (consume : f+d≤h+1) :
    c-a+24*(k+d)+10+(z+(2*r+24)*f)≤u+(2*r+24)*h+(3*r+34)*(1+k) := by
  have delta := Nat.mul_le_mul_left (2*r+24) consume
  have reports := congrArg (r*·) (show k+d=i+n by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem Route.charge {r : ℕ} (hr : unit_=r)
    (ok : g.Valid live cur) (clean : CleanTop (g.store cur) live)
    (call : g.call live cur p mid cells) (run : running_)
    (change : after_=(before_).erase p) :
    last.work-cur.work+24*(L.length+deaths)+10+g.balance r live_ last≤
      g.balance r live cur+(3*r+34)*(1+L.length) ∧
    deaths+(g.store last).card≤(g.store cur).card := by
  obtain ⟨_,_,_,_,shrink⟩ := call.packet ok clean
  obtain ⟨first,_,_,w⟩ := call.budget ok
  rw [hr] at first
  obtain ⟨rest,_,_,z,removed⟩ := Route.purgeBudgetAux hr run
  have drop : deaths+(g.store last).card≤(g.store cur).card := by omega
  obtain ⟨vis,total⟩ := run.counts
  rw [List.length_map] at vis
  rw [List.length_reverse,List.length_nil] at total
  have afterSmall : (after_).card≤(g.store last).card := Finset.card_le_card (Finset.filter_subset ..)
  have loss : (before_).card≤(after_).card+1 := by
    rw [change]
    by_cases hit : p∈before_
    · exact le_of_eq (Finset.card_erase_add_one hit).symm
    rw [Finset.erase_eq_of_notMem hit];omega
  exact ⟨invoice first rest vis total (w.trans z) (by unfold Route.backlog;omega),drop⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

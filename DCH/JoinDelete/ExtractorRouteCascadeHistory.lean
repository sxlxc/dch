module

public import DCH.JoinDelete.ExtractorRouteCascadeSession
import Mathlib.Tactic

/-! All public reports together fit within the initially hidden points. -/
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

def obscured (S : Finset Point) := S \ vertexFinset S

theorem answer_drop (S : Finset Point) (p : Point) :
    (newlyVisible S (S.erase p)).length+(obscured (S.erase p)).card≤(obscured S).card := by
  let T := S.erase p
  have a : Disjoint (vertexFinset T \ vertexFinset S) (obscured T) :=
    Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 (Finset.mem_sdiff.mp h).1
  rw [newlyVisible_length,←Finset.card_union_of_disjoint a]
  refine Finset.card_le_card ?_
  intro q hq
  rcases Finset.mem_union.mp hq with h|h
  · obtain ⟨v,b⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ (upperVertices_subset _ (mem_vertexFinset.mp v)),b⟩
  obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ mem,
    fun hit => miss (visible_in_child (Finset.erase_subset ..) mem hit)⟩

theorem answers_bound (S : Finset Point) (ps : List Point) :
    outputSize (answers S ps)≤(obscured S).card := by
  induction ps generalizing S with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    exact (Nat.add_le_add_left (ih (S.erase p)) _).trans (answer_drop S p)

variable {ps : List Point}

theorem Route.history (initial : g.Settled live cur) (legal : Eligible live cur ps) :
    ∃last cost peak,
      Session g cur live (ps.map g.dir.base) last (encoded g (answers before_ ps)) cost peak ∧
      g.Settled (switchedOff live ps) last ∧
      remainingSet (g.store last) (switchedOff live ps)=(before_) \ ps.toFinset ∧
      cost+g.balance unit_ (switchedOff live ps) last≤
        g.balance unit_ live cur+(3*unit_+34)*(ps.length+outputSize (answers before_ ps)) ∧
      cost+g.balance unit_ (switchedOff live ps) last≤
        g.balance unit_ live cur+(3*unit_+34)*(ps.length+(obscured before_).card) ∧
      peak≤cur.room+g.domain.card := by
  obtain ⟨last,cost,peak,go,next,after,bill,room⟩ := Route.historyAux rfl initial legal
  exact ⟨last,cost,peak,go,next,after,bill,bill.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (answers_bound _ _) _)) _),room⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

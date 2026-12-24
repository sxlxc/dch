module

public import DCH.JoinDelete.ExtractorRouteCascadeCall
import Mathlib.Tactic

/-! The ordered cleanup relation instantiated with each actual charged root dispatch. -/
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

def Route.purgeStep (g : Route) (live : Point → Bool) (s : Cursor) (p : Point)
    (t : Cursor) (L : List Point) :=
  g.Valid live s ∧ p∈UpperChain (g.store s) ∧
  ∃cells, g.call live s p t cells ∧ cells.map Cell.point=L

def Route.localMarks (g : Route) (live : Point → Bool) :=
  ∀q∈g.right∪g.other,live q=true

theorem Route.expose (same : g.localMarks live) (ok : g.Valid live cur)
    (seen : p∈UpperChain (g.store cur)) (dead : live p=false) :
    ∃last, g.Valid live last ∧ g.purgeStep live cur p last (newlyVisible (g.store cur) (g.store last)) ∧
      Removal live (g.store cur) (g.store last) p := by
  have mem : p∈leafPoints cur.cells := by
    have here := upperVertices_subset _ (mem_upperChain.mp seen)
    rw [Route.store,Finset.union_assoc] at here
    exact (Finset.mem_union.mp here).resolve_right (fun h => Bool.false_ne_true (dead.symm.trans (same _ h)))
  obtain ⟨last,cells,call⟩ := Route.start ok mem
  obtain ⟨next,step,_,_,report,_⟩ := call.exposed seen
  have eq : markBit live p=live := by
    funext q
    by_cases h : q=p <;> simp [markBit,h,dead]
  rw [eq] at next
  exact ⟨last,next,⟨ok,seen,cells,call,report⟩,step.subset,step.absent,
    fun q hq ne _ => step.preserve _ hq ne (.inl rfl)⟩

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

theorem Route.call.count (act : g.call live cur p last cells) (seen : p∈UpperChain (g.store cur)) :
    (g.store last).card+1=(g.store cur).card := by
  have step := (act.exposed seen).2.1
  have eq : g.store last=(g.store cur).erase p := by
    ext q
    rw [Finset.mem_erase]
    exact ⟨fun h => ⟨fun e => step.absent (e ▸ h),step.subset h⟩,
      fun h => step.preserve _ h.2 h.1 (.inl rfl)⟩
  rw [eq]
  exact Finset.card_erase_add_one (upperVertices_subset _ (mem_upperChain.mp seen))


private theorem accumulate {r a b c x y z i j k m n : ℕ}
    (f : b+y≤a+x+r*(1+i)) (g : c+z≤b+y+r*(j+k))
    {e t : ℕ} (h : e+t≤c+z+r*(m+n)) :
    e+t≤a+x+r*(j+m+1+(k+n+i)) := by
  simp only [Nat.mul_add,Nat.mul_one] at *
  omega

theorem Route.purgeBudgetAux {r : ℕ} (hr : unit_=r) (run : cascade_) :
    last.work+last.reserve≤cur.work+cur.reserve+r*(deaths+generated) ∧
    last.capacity≤cur.capacity ∧ last.peak≤max cur.peak cur.capacity ∧ cur.work≤last.work ∧
    (g.store last).card+deaths=(g.store cur).card := by
  induction run with
  | nil => exact ⟨by simp,le_rfl,le_max_left ..,le_rfl,rfl⟩
  | keep _ _ ih => exact ih
  | drop _ step _ _ ih₁ ih₂ =>
    obtain ⟨ok,seen,cells,act,data⟩ := step
    obtain ⟨fee,cap,space,mono⟩ := act.budget ok
    obtain ⟨first,c₁,h₁,m₁,d₁⟩ := ih₁
    obtain ⟨second,c₂,h₂,m₂,d₂⟩ := ih₂
    have len := congrArg List.length data
    rw [List.length_map] at len
    rw [len,hr] at fee
    refine ⟨accumulate fee first second,c₂.trans (c₁.trans cap),?_,mono.trans (m₁.trans m₂),?_⟩
    · exact h₂.trans (max_le (h₁.trans (max_le space (cap.trans (le_max_right ..))))
        (c₁.trans (cap.trans (le_max_right ..))))
    have number := act.count seen
    omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate

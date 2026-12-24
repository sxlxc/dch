module
public import DCH.Unified.Merger.DisjointCoreBack.Connect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue
open DisjointCoreFront
open Collect (Pair)


/-- The same physical events may be issued using temporarily modified search paths.
We retain the exact order of the consumed tickets and the collected separators. -/
structure Rerouted (xs : List Event) (f g : Heap) (qs : List Ticket)
    (rs : List SearchResult) : Prop where
  rows : ∃ es, es.map Event.slot = xs.map Event.slot ∧ dividers es = dividers xs ∧ Drained es f g qs rs

variable {xs : List Event} {f g : Heap} {qs : List Ticket} {rs : List SearchResult}

theorem Drained.reroute (r : Drained xs f g qs rs) : Rerouted xs f g qs rs :=
  ⟨_,rfl,rfl,r⟩

namespace Rerouted

theorem len (r : Rerouted xs f g qs rs) : qs.length = xs.length := by
  obtain ⟨es,e,_,d⟩ := r.rows
  exact (show qs.length = es.length by simpa using congrArg List.length d.order).trans
    (by simpa using congrArg List.length e)

theorem hits (r : Rerouted xs f g qs rs) : List.Forall₂ Sound qs rs := by
  obtain ⟨_,_,_,d⟩ := r.rows
  exact d.hits

theorem domain (r : Rerouted xs f g qs rs) : g.keys = f.keys \ (xs.map Event.slot).toFinset := by
  obtain ⟨_,e,_,d⟩ := r.rows
  exact d.domain.trans (by rw [e])

theorem keep (r : Rerouted xs f g qs rs) (i) (m : i ∉ xs.map Event.slot) (n : i ∉ dividers xs) :
    g.lookup i = f.lookup i := by
  obtain ⟨_,e,v,d⟩ := r.rows
  exact d.keep i (by rw [e]; exact m) (by rw [v]; exact n)

theorem records (r : Rerouted xs f g qs rs) :
    ∀ p ∈ qs.zip rs, ∃ u, f.lookup (Collect.sep p) = some u ∧
      g.lookup (Collect.sep p) = some (Collect.saved p u) := by
  obtain ⟨_,_,_,d⟩ := r.rows
  exact d.records

theorem work {L : List Point} (r : Rerouted xs f g qs rs) (bound : xs.length ≤ 2*L.length+12) :
    queueWork xs.length rs ≤ queueRate * (1+L.length+(departures qs rs).length) := by
  obtain ⟨es,e,_,d⟩ := r.rows
  have n : es.length = xs.length := by simpa using congrArg List.length e
  rw [←n] at bound ⊢
  exact d.work bound

end Rerouted
end DCH.Unified.Merger.DisjointCoreBack

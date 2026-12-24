module

public import DCH.Unified.Merger.GuardWindowBridge.Dispatch
public import DCH.Merger.Machine.BridgeGeneralBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open BridgeCode BypassTable Schedule

/-- Assignment to native executions is specified on the input equality
records, independently of allocation addresses and of search results. -/
structure Launch (I : Inputs) (side : Bool) (v : SpliceView) (L : List Point)
    (damage : Damage) (es : Entries) (qs : List Event) where
  pre : List Point
  post : List Point
  view : v.Valid (I.side side).toFinset ((I.replace side v.old L).side side).toFinset
  gone : v.old ∉ (I.replace side v.old L).points
  cut : I.visible = pre ++ v.old :: post
  packet : SeedPacket (I.side side).toFinset (I.side (!side)).toFinset v.old
  table : Bool → List Saved
  keys : ∀ g, savedPairs (table g) = packet.pairs v side g
  fromTape : ∀ g, (table g).Sublist es
  edge : Event → Edge
  run : Edge → ExecutedSearch
  distinct : (qs.map edge).Nodup
  matchQ : ∀ q ∈ qs, Model q.query (run (edge q))
  finish : ∀ e ∈ qs.map edge, (run e).finish = e
  adjacent : ∀ e ∈ qs.map edge, Adjacent (upperVertices (I.replace side v.old L).points) e.1 e.2
  target : ∀ e ∈ qs.map edge, e.2 ∈ editedEnds I (I.replace side v.old L) post
  origin : ∀ e ∈ qs.map edge, Launched (I.replace side v.old L) table (run e)

variable {I : Inputs} {side : Bool} {v : SpliceView} {L : List Point} {a : Damage}
    {es : Entries} {events : List Event} {qs : List Queue.Ticket}

def Launch.bind (l : Launch I side v L a es events)
    (record : qs.map unpack = events) (pairs : savedPairs es = a.pairs) :
    Family I side v L a qs := by
  have eq : qs.map (l.edge ∘ unpack) = events.map l.edge := by rw [← List.map_map,record]
  have sub (g) : savedPairs (l.table g) ⊆ a.pairs := by
    rw [← pairs]
    intro e m
    exact List.mem_toFinset.mpr (((l.fromTape g).map _).subset (List.mem_toFinset.mp m))
  refine ⟨l.pre,l.post,l.view,l.gone,l.cut,l.packet,l.table,l.keys,l.edge ∘ unpack,l.run,
    eq.symm ▸ l.distinct,?_,?_,?_,?_,?_,?_⟩
  · intro q m
    exact l.matchQ (unpack q) (record ▸ List.mem_map_of_mem m)
  · rw [eq];exact l.finish
  · rw [eq];exact l.adjacent
  · rw [eq];exact l.target
  · rw [eq];exact l.origin
  rw [eq]
  intro e m
  obtain ⟨g,_,_,origin,_⟩ := l.origin e m
  exact origin.uses_saved (sub g) (sub (!g))

end Billing

end DCH.Unified.Merger.GuardWindowBridge

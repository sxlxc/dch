module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open CertRefine GuardWindowBridge Schedule MergerBands
variable {events : List Event} {e : Event} {h phy : Heap} {pool : Finset Point} {es : Entries}

/-- The physical event log, before the search chains have been clipped. -/
structure Log (h : Heap) (xs : List Event) : Prop where
  unique : (xs.map Event.slot).Nodup
  live : ∀ e ∈ xs, h.lookup e.slot = some e.row
  dividers : ∀ e ∈ xs, ∃ i, e.row 2 = .ptr i ∧ i ∈ h
  links : ∀ pre a rest, xs = pre ++ a::rest → a.row 3 = headE rest

theorem Log.mono (log : Log f events) (inc : Seed.Contains f h) : Log h events := by
  refine ⟨log.unique,fun _ m => inc _ _ (log.live _ m),?_,log.links⟩
  intro a m
  obtain ⟨i,eq,mem⟩ := log.dividers _ m
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
  exact ⟨_,eq,Finmap.mem_of_lookup_eq_some (inc _ _ rd)⟩

theorem Log.cons (log : Log f events) (fresh : e.slot ∉ f)
    (next : e.row 3 = headE events) (sep : ∃ i, e.row 2 = .ptr i ∧ i ∈ f) :
    Log (f.insert e.slot e.row) (e::events) := by
  have old := log.mono (Divide.include_insert fresh e.row)
  refine ⟨List.nodup_cons.mpr ⟨?_,log.unique⟩,?_,?_,?_⟩
  · intro m
    obtain ⟨v,m,eq⟩ := List.mem_map.mp m
    exact fresh (eq ▸ Finmap.mem_of_lookup_eq_some (log.live _ m))
  · intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact Finmap.lookup_insert _
    exact old.live _ m
  · intro a m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,ptr,mem⟩ := sep
      exact ⟨_,ptr,Finmap.mem_insert.mpr (.inr mem)⟩
    exact old.dividers _ m
  intro pre a rest eq
  cases pre with
  | nil => cases eq;exact next
  | cons v pre => exact log.links _ _ _ (List.cons.inj eq).2

theorem Log.stream (log : Log h events)
    (cert : ∀ a ∈ events, (∃ base, Valid base pool es a) ∧
      Nonempty (DisjointCoreBack.LocalSearch.Clipped phy a) ∧ a.slot ∉ phy) :
    DisjointCoreBack.LocalSearch.Stream h phy pool es events := by
  induction events with
  | nil => exact ⟨⟩
  | cons a events ih =>
    obtain ⟨v,c,m⟩ := cert _ List.mem_cons_self
    refine ⟨log.live _ List.mem_cons_self,log.links [] _ _ rfl,v,c,m,
      ih ⟨(List.nodup_cons.mp log.unique).2,fun _ m => log.live _ (.tail _ m),
      fun _ m => log.dividers _ (.tail _ m),?_⟩ (fun _ m => cert _ (.tail _ m))⟩
    exact fun pre b rest eq => log.links (a::pre) _ _ (congrArg (List.cons a) eq)

def request (s : State) (q : Exact.Query) (search : Update.Query) : Update.Query :=
  {search with z := separator q, sep := sepAddr s}

def event (s : State) (east : Bool) (q : Exact.Query) (search : Update.Query) :=
  Emit.ticket (staged s east q) (request s q search)

end DCH.Unified.Merger.TwoPhaseEngine.Contact

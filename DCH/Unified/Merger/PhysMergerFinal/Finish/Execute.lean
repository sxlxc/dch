module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Second
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

theorem reverse_unique {k k' limit : ℕ} {v t : DisjointCoreTwoPhase.State}
    {z e : Refine.Scratch} {s : Store (R_tp+(R_win+R_tp)) 10}
    (a : (second b).Runs s (Refine.packed t e) k limit)
    (a' : (second b).Runs s (Refine.packed v z) k' limit) : t = v ∧ e = z := by
  obtain ⟨x,eq,one,_⟩ := a.call
  obtain ⟨y,other,two,_⟩ := a'.call
  have same := eq.symm.trans ((congrArg (second b).memory (one.unique two).1).trans other)
  constructor
  · have eq := congrArg (Store.base (R:=R_tp) (K:=R_win+R_tp)) same
    change (t.extend e).base = (v.extend z).base at eq
    simpa only [Store.base_extend] using eq
  have eq := congrArg (Store.extra (R:=R_tp) (K:=R_win+R_tp)) same
  funext i
  have val := congrFun eq i
  simpa [Refine.packed,Store.extra,Banks.store,Store.extend] using val

theorem execute (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (all : ∀ᶠ τ in levels, Nonempty (First a target elapsed τ))
    (initial : Refine.Scratch) (rc : Cost.Recorded (Ticket.journal initial) job.x job.lo job.a.pivot job.hi) (C : ℕ)
    (bound : target.size ≤ peak 0 * (volume I + xs.length) + f.keys.card) :
    ∃ events div s y e k, (second b).Runs (Refine.packed (active (arena target)) initial)
      (Refine.packed y e) k (ceiling C*(volume I+xs.length)+f.keys.card) ∧
      Bridge.Searches job events div ∧
      ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
        Nonempty (Passage first s y events div initial e (200+k)) := by
  obtain ⟨s,events,div,stream,geo,taken⟩ := Bridge.launch actual edit all rc
  let limit := ceiling C*(volume I+xs.length)+f.keys.card
  have ready := all.and ((Reverse.Marked.access (w:=job) edit.pivot.2.2.2).and taken)
  have any : ∃ k y e, (second b).Runs (Refine.packed (active (arena target)) initial)
      (Refine.packed y e) k limit := by
    obtain ⟨τ,⟨first⟩,ok,cert⟩ := ready.exists
    obtain ⟨k,y,e,go,_⟩ := second_at edit first (cert first) ok stream geo C bound
    exact ⟨_,_,_,go⟩
  obtain ⟨y,e,run⟩ := Nat.find_spec any
  refine ⟨events,div,s,y,e,_,run,stream,?_⟩
  filter_upwards [ready] with τ step
  obtain ⟨⟨first⟩,ok,cert⟩ := step
  obtain ⟨k,y',e',go,⟨done⟩⟩ := second_at edit first (cert first) ok stream geo C bound
  obtain ⟨rfl,rfl⟩ := reverse_unique run go
  exact ⟨first,⟨{done with price := (Nat.add_le_add_left (Nat.find_min' any ⟨_,_,go⟩) _).trans done.price}⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Finish
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Retarget
import Mathlib.Tactic

/-! Replace the unordered traversal log with a physical descending stream including the shifted contacts. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}


open Refinement
variable {cursor : CursorMem} {a : Enclosed w cursor} {rows : List SiteData} {k : ℕ} {outcome : Mixed.Sweep.WideMem}
  {pass : Pass a g rows τ outcome k} {board : Fin Whole → Word} {d : Arena} {rs : Results w τ}
  {dv : Heap}

open Refresh (Parcel)

def program : Machine := .seq (port 27) release (.seq (port 27) traverse flipLog)

theorem program_runs (dec : Decoded pass board d rs dv es) (search : Bool → Update.Query) :
    ∃ v raw div, program.Runs (active d) v (20*pass.events.length + 350*es.length + 50)
      ((active d).size + 4*es.length) ∧
      Output w τ (active d) v es (Parcel.assemble pass.plans rs) raw div := by
  obtain ⟨s,free,sheet,empty,bank⟩ := discard dec
  have cap : s.size ≤ (active d).size := free.output_size
  have zero : saved (active d) (arg 9) = .nil := by
    rw [dec.saved_eq,Function.update_of_ne (by decide),pass.empty]
  have top : saved s (arg 3) = Reverse.cur es := by
    rw [bank _ (by decide),dec.saved_eq,Function.update_self]
  let bs : List (SiteBand (oldInner w τ) (edited w τ) (family w τ)) := Parcel.assemble pass.plans rs
  let rep : Second.Repaired bs := (Refresh.stack pass.ctx pass.aligned dec.sweep.reports).repaired
  obtain ⟨v,walk,sv,buf⟩ := traverse_runs ⟨pass.ctx⟩ rep sheet dec.fit (bank.nil zero)
    empty top search
  obtain ⟨t,turn,sv',out⟩ := flipLog_runs buf (sv.nil (bank.nil zero))
  obtain ⟨raw,div,res⟩ := finish sheet out (bank.trans (sv.trans sv'))
  have bound := ends_bound bs.reverse
  have len : bs.reverse.length = es.length := dec.fit.length_eq
  rw [len] at bound
  have size : v.size ≤ s.size + 4*es.length := walk.output_size
  have eq : d.size = (active d).size := rfl
  exact ⟨_,_,_,(Routine.seq_runs _ free (Routine.seq_runs _ walk turn)).mono
    (by omega) (by omega),res⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Between
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Program
import Mathlib.Tactic

/-! Reissue a lost right contact, traverse the slab, then reissue a lost left contact. The journal and all source banks survive. -/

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

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open Refine (main packed Code Scratch)
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {words : Words} {init : Scratch} {marks : List (Mark w τ)}
open Refinement
variable {cursor : CursorMem} {a : Enclosed w cursor} {rows : List SiteData} {k : ℕ} {outcome : Mixed.Sweep.WideMem}
  {pass : Pass a g rows τ outcome k} {board : Fin Whole → Word} {d : Arena} {rs : Results w τ}
  {dv : Heap}

open Refresh (Parcel)


def extended : Code :=
  .seq (main (port 27)) (release.bank _)
    (.seq (main (port 27)) (outer true)
      (.seq (main (port 27)) (traverse.bank _)
        (.seq (main (port 27)) (outer false) (flipLog.bank _))))

theorem reverse_short {α : Type} {xs : List α} (short : xs.length ≤ 1) : xs.reverse = xs := by
  rcases xs with _ | ⟨_, _ | ⟨_,_⟩⟩
  · rfl
  · rfl
  simp at short

def Trace (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (bs : List (SiteBand (oldInner w τ) (edited w τ) (family w τ)))
    (events : List Event) (div : Heap) :=
  ∃ r l, Fringe w τ true r ∧ Fringe w τ false l ∧
    (r = [] ∨ ∃ o, Incident w true o ∧ OriginAt w τ true o r) ∧
    (l = [] ∨ ∃ o, Incident w false o ∧ OriginAt w τ false o l) ∧
    (r ++ bs.reverse.flatMap ends ++ l).Forall₂ (Stamped w τ div) events

theorem Trace.retarget {div : Heap} (a : Trace w τ bands events div) (change : Event → Update.Query) :
    Trace w τ bands (events.map (Ticket.retarget change)) div := by
  obtain ⟨r,l,e,u,hr,hl,ok⟩ := a
  refine ⟨r,l,e,u,hr,hl,?_⟩
  generalize r ++ bands.reverse.flatMap ends ++ l = bs at *
  induction ok with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih

theorem extended_runs (dec : Decoded pass board d rs dv es) (search : Bool → Update.Query)
    (rc : Recorded (journal init) w.x w.lo w.a.pivot w.hi) (ok : Adequate w τ) :
    ∃ v raw div, extended.Runs (packed (active d) init) (packed v init)
      (20*pass.events.length + 350*es.length + 320) ((active d).size + 4*es.length + 4) ∧
      Output w τ (active d) v es (Parcel.assemble pass.plans rs) raw div ∧ Serves w raw ∧
      Trace w τ (Parcel.assemble pass.plans rs) raw div := by
  obtain ⟨s,free,sheet,empty,bank⟩ := discard dec
  have cap : s.size ≤ (active d).size := free.output_size
  have zero : saved (active d) (arg 9) = .nil := by
    rw [dec.saved_eq,Function.update_of_ne (by decide),pass.empty]
  have top : saved s (arg 3) = Reverse.cur es := by
    rw [bank _ (by decide),dec.saved_eq,Function.update_self]
  let bs : List (SiteBand (oldInner w τ) (edited w τ) (family w τ)) := Parcel.assemble pass.plans rs
  let rep : Second.Repaired bs := (Refresh.stack pass.ctx pass.aligned dec.sweep.reports).repaired
  have buf : Buffer w τ s.heap s [] :=
    ⟨[],empty,⟨by simp [ids],by simp [ids],by simp [ids],fun _ _ lk => lk⟩,trivial,.nil⟩
  have inc : Contains w.ext s.heap := fun _ _ lk => sheet.rows.keep _ _ (TieBookWrapper.leftRead lk)
  obtain ⟨r,hi,one,sv,first,east,orr,hr⟩ := outer_runs inc buf pass.ctx rep ok rc true (search true)
  rw [List.append_nil] at first
  have pos : saved r (arg 3) = Reverse.cur es := (sv _ (by decide)).trans top
  obtain ⟨u,walk,sv',body⟩ := traverse_after (marks:=hi) ⟨pass.ctx⟩ rep sheet dec.fit
    ((bank.trans sv).nil zero) (by rw [reverse_short east.1];exact first) pos search
  obtain ⟨v,lo,two,sv'',both,west,orl,hl⟩ := outer_runs inc body pass.ctx rep ok rc false (search false)
  have saved_ := bank.trans (sv.trans (sv'.trans sv''))
  have all : Buffer w τ s.heap v (hi ++ bs.reverse.flatMap ends ++ lo).reverse := by
    rw [List.reverse_append,reverse_short west.1]
    exact both
  obtain ⟨t,turn,last_,out⟩ := flipLog_runs all (saved_.nil zero)
  obtain ⟨raw,div,res,ordered⟩ := finish_with east west sheet out (saved_.trans last_)
  have bound := ends_bound bs.reverse
  have len : bs.reverse.length = es.length := dec.fit.length_eq
  rw [len] at bound
  have e := east.1
  have l := west.1
  have sz₁ : r.size ≤ s.size+2 := one.output_size
  have sz₂ : u.size ≤ r.size + 4*es.length := walk.output_size
  have sz₃ : v.size ≤ u.size+2 := two.output_size
  have eq : d.size = (active d).size := rfl
  let i := main (port 27)
  have run := Routine.seq_runs i (Routine.bank_runs _ init free)
    (Routine.seq_runs i one (Routine.seq_runs i (Routine.bank_runs _ init walk)
      (Routine.seq_runs i two (Routine.bank_runs _ init turn))))
  refine ⟨_,_,_,run.mono ?_ (by omega),res,serves pass.ctx east west hr hl ordered,hi,lo,east,west,orr,orl,ordered⟩
  rw [List.length_append,List.length_append]
  omega
end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

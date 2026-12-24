module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.IssueOuter
import Mathlib.Tactic

/-! One optional incident ticket per side, with an explicit witness for every incident owner. -/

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

def scanOuter (east : Bool) : List (Fin 6) → Code
  | [] => .skip _ _
  | j::js => decideEntry east j (issueOuter east j) (scanOuter east js)

def OriginAt (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (east : Bool) (o : OwnerRec) (ms : List (Mark w τ)) :=
  ∃ e q, (east,e) ∈ ms ∧ Found w τ east e q ∧ Origin w east o q

theorem scanOuter_runs (inc : Contains w.ext base) (a : Buffer w τ base s marks)
    (context : Stage2Input τ (frontSource w.post)) (rep : Second.Repaired bands)
    (ok : Adequate w τ) (rc : Recorded (journal init) w.x w.lo w.a.pivot w.hi)
    (east : Bool) (js : List (Fin 6)) (search : Update.Query) :
    ∃ t ms, (scanOuter east js).Runs (packed s init) (packed t init) (80+6*js.length) (s.size+2) ∧
      Keep s t ∧ Buffer w τ base t (ms ++ marks) ∧ Fringe w τ east ms ∧
      (ms = [] ∨ ∃ o, Incident w east o ∧ OriginAt w τ east o ms) ∧
      ∀ i ∈ js, ∀ o, Incident w east o → Encodes (journal init) i o → OriginAt w τ east o ms := by
  induction js with
  | nil =>
    have le : (packed s init).size ≤ s.size+2 := Nat.le_add_right _ _
    exact ⟨s,[],(Routine.skip_runs _).mono (by decide) le,fun _ _ => rfl,a,fringe_empty ..,.inl rfl,by simp⟩
  | cons j js ih =>
    rw [scanOuter,List.length_cons,Nat.mul_add,Nat.mul_one,←Nat.add_assoc 80 (6 * js.length) 6]
    by_cases use : Eligible (journal init) east j
    · obtain ⟨o,contact,code⟩ := (eligibility rc j east).mp use
      obtain ⟨e,q,ext,hit,lookup⟩ := ok _ rep context east _ contact
      obtain ⟨t,go,sv,buf⟩ := issueOuter_runs inc a code lookup hit search
      refine ⟨t,[(east,e)],decideEntry_runs _ _ (by omega) ?_,sv,buf,⟨by simp,?_⟩,.inr ⟨o,contact,_,_,List.mem_cons_self,hit,lookup⟩,?_⟩
      · rw [ite_eq_left use]
        exact go.mono (by omega) le_rfl
      · intro m hm;cases List.mem_singleton.mp hm;exact ⟨rfl,ext⟩
      intro i _ y incident _
      cases contact.unique incident
      exact ⟨_,_,List.mem_cons_self,hit,lookup⟩
    obtain ⟨t,ms,go,sv,buf,ext,orig,exact_⟩ := ih
    refine ⟨t,ms,decideEntry_runs _ _ (by omega) ?_,sv,buf,ext,orig,?_⟩
    · rwa [ite_eq_right use]
    intro i m y incident enc
    rcases List.mem_cons.mp m with rfl|m
    · exact (use ((eligibility rc _ _).mpr ⟨y,incident,enc⟩)).elim
    exact exact_ i m y incident enc

def outer (east : Bool) := scanOuter east (List.finRange 6)

theorem outer_runs (inc : Contains w.ext base) (a : Buffer w τ base s marks)
    (context : Stage2Input τ (frontSource w.post)) (rep : Second.Repaired bands)
    (ok : Adequate w τ) (rc : Recorded (journal init) w.x w.lo w.a.pivot w.hi)
    (east : Bool) (search : Update.Query) :
    ∃ t ms, (outer east).Runs (packed s init) (packed t init) 116 (s.size+2) ∧
      Keep s t ∧ Buffer w τ base t (ms ++ marks) ∧ Fringe w τ east ms ∧
      (ms = [] ∨ ∃ o, Incident w east o ∧ OriginAt w τ east o ms) ∧
      ∀ o, Incident w east o → OriginAt w τ east o ms := by
  obtain ⟨t,ms,run,sv,buf,ext,orig,all⟩ := scanOuter_runs inc a context rep ok rc east (List.finRange 6) search
  refine ⟨t,ms,run.mono (by rw [List.length_finRange]) le_rfl,sv,buf,ext,orig,?_⟩
  intro y incident
  obtain ⟨j,enc⟩ := rc.covers _ incident.damaged
  exact all j (by simp) y incident enc

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

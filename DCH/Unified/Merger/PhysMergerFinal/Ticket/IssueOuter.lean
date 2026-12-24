module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Locate
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Switch
import Mathlib.Tactic

/-! Copy a surviving pair of source nodes from the journal and append its new divider and event rows. -/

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

theorem packed_put (s : State) (init : Scratch) (d : Fin R_tp) (w : Word) :
    (packed s init).put (main d) w = packed (s.put d w) init := by
  refine (Store.mk.injEq ..).mpr ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases eq : j = d
    · subst j; simp [packed,Banks.store,Store.put,Store.extend,main]
    · simp [packed,Banks.store,Store.put,Store.extend,main,Function.update_of_ne eq,
        Function.update_of_ne (fun h => eq (Fin.castAdd_inj.mp h))]
  have ne : Fin.natAdd R_tp j ≠ Fin.castAdd (R_win+R_tp) d := by
    intro e;have := congrArg Fin.val e;simp at this;omega
  simp [packed,Banks.store,Store.put,Store.extend,main,Function.update_of_ne ne]

def copyNodes (j : Fin 6) : Step (R_tp+(R_win+R_tp)) 10 := .seqList [
  .copy (address (Cost.slot j 2)) (main (port 20)),
  .copy (address (Cost.slot j 3)) (main (port 21))]

def issueOuter (east : Bool) (j : Fin 6) : Code :=
  .seq (main (port 27)) ((copyNodes j).toRoutine (main (port 27)))
    ((Routine.seq (port 27) ((edgeLocate east).toRoutine (port 27)) (write.toRoutine (port 27))).bank _)

theorem issueOuter_runs (inc : Contains w.ext base) (a : Buffer w τ base s marks)
    (enc : Encodes (journal init) j o) (orig : Origin w east o q) (ok : Found w τ east e q)
    (search : Update.Query) :
    ∃ t, (issueOuter east j).Runs (packed s init) (packed t init) 80 (s.size+2) ∧
      Keep s t ∧ Buffer w τ base t ((east,e)::marks) := by
  let u := (s.put (port 20) (.ptr o.leftSrc.node)).put (port 21) (.ptr o.rightSrc.node)
  have copy : (copyNodes j).exec (packed s init) = some (packed u init) := by
    simp [copyNodes,Step.seqList,Step.exec,address_eq,packed_put,u,enc.2.2.1,enc.2.2.2]
  have one := (Step.sound _ (main (port 27)) copy).1
  have sub : Contains w.ext u.heap := fun _ _ rd => a.release _ _ (inc _ _ rd)
  have sv : saved u = saved s := by funext k;simp [u,reg_saved,Store.put,apart]
  obtain ⟨v,find,hp,bank,ports⟩ :=
    edgeLocate_runs sub orig (by simp +decide [u,Store.put]) (by simp [u,Store.put])
  obtain ⟨t,put,stable,_,buf⟩ := (a.move hp (bank.trans sv)).write ports ok search
  have sz : v.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  have run := Routine.seq_runs (port 27) find put
  have call := Routine.seq_runs (main (port 27)) one (Routine.bank_runs _ init run)
  refine ⟨t,call.mono (by simp [copyNodes,Step.seqList,Step.cost]) ?_,fun i n => (stable i n).trans (congrFun (bank.trans sv) i),buf⟩
  change max ((packed s init).size + 0) (max u.size (v.size+2)) ≤ _
  rw [show (packed s init).size = s.size from rfl,show u.size = s.size from rfl,sz]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

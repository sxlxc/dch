module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.OuterCoverage
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Finish
import Mathlib.Tactic

/-! The existing reverse walk appends to the journal after any surviving eastern crossing. -/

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

theorem traverse_after
    (ctx : Nonempty (Stage2Input τ (frontSource w.post)))
    (rep : Second.Repaired bands)
    (sheet : Sheet w.data (!b) (w.ext ∪ f) base es)
    (fit : bands.reverse.Forall₂ (Fits τ) es)
    (nil : s.reg nilReg = .nil) (buf : Buffer w τ base s marks.reverse)
    (top : saved s (arg 3) = Reverse.cur es) (search : Bool → Update.Query) :
    ∃ t, traverse.Runs s t (162*es.length+3) (s.size+4*es.length) ∧ Keep s t ∧
      Buffer w τ base t (marks ++ bands.reverse.flatMap ends).reverse := by
  let u := s.put (port 0) (Reverse.cur es)
  have ex : start.exec s = some u := by simp [start,Step.exec,u,reg_saved] at top ⊢;rw [top]
  have one : (start.toRoutine (port 27)).Runs s u 1 s.size := (Step.sound _ _ ex).1
  have bank : saved u = saved s := by funext j;simp [reg_saved,u,Store.put,apart]
  have inc : Contains w.ext base := fun _ _ lk => sheet.rows.keep _ _ (TieBookWrapper.leftRead lk)
  have live (e : Entry) (m : e ∈ es) : e.live w.data (!b) base ∧ e.ids.Nodup := by
    obtain ⟨l,r,rfl⟩ := List.append_of_mem m
    have nd := sheet.rows.unique
    rw [List.flatMap_append,List.flatMap_cons] at nd
    exact ⟨sheet.live _ m,(List.nodup_append.mp (List.nodup_append.mp nd).2.1).1⟩
  obtain ⟨t,go,sv,out⟩ := walk_runs ctx rep (fun _ m => List.mem_reverse.mp m) inc
    (buf.move (v:=u) rfl bank) ((congrFun bank (arg 9)).trans nil) (by simp [u,Store.put])
    sheet.links live fit search
  rw [List.reverse_append]
  have sz : u.size = s.size := rfl
  exact ⟨_,(Routine.seq_runs _ one go).mono (by omega) (by omega),
    fun _ n => (sv _ n).trans (congrFun bank _),out⟩



end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

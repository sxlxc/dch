module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Grouped
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Drain
import Mathlib.Tactic

/-! The complete stack decoder performs a linear number of pointer
operations, never allocates, and only releases the selected markers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}
open DCH.Unified.JoinDelete

variable {o u : Signal} {as₀ bs₀ cs₀ : List Signal} {cs : List (List Signal)}
  {l r w : Word} {i₀ i₁ i₂ : Fin R_tp}
variable {i₃ i₄ : Fin R_tp}

def program : Machine := .seq (port 27) reduce drain

def cost (n : ℕ) := reduceCost n + 1 + drainCost n

theorem cost_eq (n : ℕ) : cost n = 52*n + 5 := by
  have head : turn.cost = 35 := by decide
  have tail : drainTurn.cost = 13 := by decide
  unfold cost reduceCost turnCost drainCost
  rw [head,tail];omega

theorem reverse_chunks (cs : List (List Signal)) : cs.reverse.flatten.Perm cs.flatten := by
  induction cs with
  | nil => exact .refl _
  | cons ds cs ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton,List.flatten_cons]
    exact (ih.append_right _).trans List.perm_append_comm

theorem program_runs (trace : Traced τ W items rs ds) (read : Tape s.heap .nil ds)
    (pos : saved s (arg 3) = start ds .nil) (nil : saved s (arg 9) = .nil) (nd : (names ds).Nodup) :
    ∃ t out, program.Runs s t (cost ds.length) s.size ∧ Tape t.heap .nil out ∧
      saved t = Function.update (saved s) (arg 3) (start out .nil) ∧
      Ordered τ W items rs out ∧ out.Perm (ds.filter keep) ∧
      Away s.heap t.heap ds ∧ t.heap.keys = s.heap.keys \ (ds.filterMap Signal.spare).toFinset := by
  obtain ⟨v,cs,first,stack,ptr,regs,groups,perm,away,keys⟩ := reduce_runs trace read pos nil nd
  have sub := (List.filter_sublist (p:=keep) (l:=ds)).map Signal.addr
  have uniq : (names cs.flatten).Nodup :=
    (perm.map _).nodup_iff.mpr (nd.sublist sub)
  have cur' : v.reg cur = .nil := by
    change saved v (arg 3) = _
    rw [regs,Function.update_self]
  have zero' : v.reg zero = .nil := by
    change saved v (arg 9) = _
    rw [regs,Function.update_of_ne (by decide : arg 9 ≠ arg 3),nil]
  obtain ⟨t,last,edit,tape,bank⟩ := drain_runs (es:=[]) stack ptr trivial (by rwa [List.append_nil]) cur' zero'
  rw [List.append_nil] at tape bank
  refine ⟨t,_,(Routine.seq_runs _ first last).mono ?_ (max_le le_rfl first.output_size),tape,
    by rw [bank,regs,Function.update_idem],groups.ordered,(reverse_chunks cs).trans perm,
    ?_,edit.keys.trans keys⟩
  · have bound : cs.length ≤ ds.length := by rw [groups.length,trace.length];omega
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _) _
  intro i h
  exact (edit.away i (fun m => h (sub.subset ((perm.map _).subset m)))).trans (away i h)


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

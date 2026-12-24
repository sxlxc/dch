module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Arena
public import DCH.Unified.Merger.PhysMergerFinal.Decode.DrainOne
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Grouped
import Mathlib.Tactic

/-! Select the next turn using the original two polarity tags, the two
stationary tests and the retained endpoint query. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Decode (Signal Tape Stacked Grouped Traced)
open Reverse (Entry Sheet Links)
open Refinement (Arena active Extra Whole Mode Roles Contacts Identified description mode)
open Launch (Report oldInner edited family StageWidth BankSize)
open Refresh (Parcel Packet)
open CertRefine.Seed (Contains)
open Probe (Count pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g : Heap} {r : Report} {tags : Roles}
  {d t v : Arena} {s : State} {i : Fin 24} {side : Bool}
  {ds : List Signal} {cs : List (List Signal)} {es ys : List Entry} {en : Entry}
  {k limit n : ℕ}

abbrev Code := Routine (Whole+R_tp) 10
abbrev Index := Fin (Whole+R_tp)

def reg (i : Fin R_tp) := Banks.right Whole R_tp i
def zero := reg (slot (arg 9))
def guard := reg (port 27)
def label (a : Bool) (i : Fin 24) : Index :=
  Fin.castAdd R_tp (Banks.right (StageWidth+R_tp) Count (pos a i))
def report (i : Fin BankSize) : Index :=
  Fin.castAdd R_tp (Fin.castAdd Count (Fin.castAdd R_tp (Fin.castAdd R_tp i)))
def check (a : Bool) (i : Fin 24) : Index :=
  report (Fin.castAdd Launch.Words (Launch.flagAt a i))
def endpoint (i : Fin 24) : Index :=
  report (Banks.right Launch.Width Launch.Words (Launch.index (pos false i) 0))

structure Stored (d : Arena) (r : Report) (tags : Roles) : Prop where
  report : d.base.base.base.base.reg = r.reg
  tags : d.base.extra = tags

theorem Stored.move (a : Stored d r tags) (eq : t.base.reg = d.base.reg) :
    Stored t r tags := by
  obtain ⟨report,tags⟩ := a
  exact ⟨(congrArg (fun regs : Fin Whole → Word =>
    (show Refinement.Full from ⟨regs,∅⟩).base.base.base.reg) eq).trans report,
    (congrArg (fun regs : Fin Whole → Word =>
      (show Refinement.Full from ⟨regs,∅⟩).extra) eq).trans tags⟩

theorem Stored.label (a : Stored d r tags) (b : Bool) (i : Fin 24) :
    d.reg (label b i) = tags (pos b i) := congrFun a.tags _

theorem Stored.flag (a : Stored d r tags) (b : Bool) (i : Fin 24) :
    d.reg (check b i) = Refinement.flag r b i :=
  congrFun a.report (Fin.castAdd Launch.Words (Launch.flagAt b i))

theorem Stored.hit (a : Stored d r tags) (i : Fin 24) :
    d.reg (endpoint i) = Refinement.hit r false i :=
  congrFun a.report (Banks.right Launch.Width Launch.Words (Launch.index (pos false i) 0))

def branch (i : Fin 24) (act : Mode → Code) : Code :=
  ifEq (label false i) zero
    (ifEq (label true i) zero (act .vacant) (act .prior))
    (ifEq (check false i) zero
      (ifEq (endpoint i) zero (act .retired)
        (ifEq (check true i) zero (act (.visit true true)) (act (.visit true false))))
      (ifEq (check true i) zero (act (.visit false true)) (act (.visit false false))))

theorem branch_runs (book : Stored d r tags) (nil : saved (active d) (arg 9) = .nil)
    (act : Mode → Code)
    (go : (act (mode r tags i)).Runs d t k limit) :
    (branch i act).Runs d t (k+4) limit := by
  have label (b) : d.reg (label b i) = d.reg zero ↔ tags (pos b i) = .nil :=
    by rw [book.label b i,show d.reg zero = .nil from nil]
  have check (b) : d.reg (check b i) = d.reg zero ↔ Refinement.flag r b i = .nil :=
    by rw [book.flag b i,show d.reg zero = .nil from nil]
  have hit : d.reg (endpoint i) = d.reg zero ↔ Refinement.hit r false i = .nil :=
    by rw [book.hit i,show d.reg zero = .nil from nil]
  have size := go.input_size
  unfold mode at go
  by_cases lo : tags (pos false i) = .nil
  · rw [ite_eq_left lo] at go
    split at go
    · exact (ifEq_true ((label false).mpr lo) (ifEq_true ((label true).mpr ‹_›) go)).mono
        (by omega) (by omega)
    exact (ifEq_true ((label false).mpr lo) (ifEq_false (mt (label true).mp ‹_›) go)).mono
      (by omega) (by omega)
  rw [ite_eq_right lo] at go
  have n := mt (label false).mp lo
  by_cases a : Refinement.flag r false i = .nil
  · by_cases b : Refinement.hit r false i = .nil
    · rw [ite_eq_left (And.intro a b)] at go
      exact (ifEq_false n (ifEq_true ((check false).mpr a) (ifEq_true (hit.mpr b) go))).mono
        (by omega) (by omega)
    by_cases c : Refinement.flag r true i = .nil
    · simp [a,b,c] at go
      exact (ifEq_false n (ifEq_true ((check false).mpr a) (ifEq_false (mt hit.mp b)
        (ifEq_true ((check true).mpr c) go)))).mono le_rfl (by omega)
    simp [a,b,c] at go
    exact (ifEq_false n (ifEq_true ((check false).mpr a) (ifEq_false (mt hit.mp b)
      (ifEq_false (mt (check true).mp c) go)))).mono le_rfl (by omega)
  by_cases c : Refinement.flag r true i = .nil
  · simp [a,c] at go
    exact (ifEq_false n (ifEq_false (mt (check false).mp a)
      (ifEq_true ((check true).mpr c) go))).mono (by omega) (by omega)
  simp [a,c] at go
  exact (ifEq_false n (ifEq_false (mt (check false).mp a)
    (ifEq_false (mt (check true).mp c) go))).mono (by omega) (by omega)


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave

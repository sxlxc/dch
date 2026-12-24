module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Bank
import Mathlib.Tactic

/-! The opposite end is needed only for exhaustion. Save its two terminal cache keys before reusing the working registers, then save the site address for the trim. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load fill fill_runs)
abbrev Saved := TableWidth + 3
abbrev Header := Saved + 1
abbrev HeaderMem := Store Header 10
def targets (back : Bool) (i : Fin 24) : Fin 3 → Source TableWidth :=
  ![.copy (portOf (high 6)),.copy (portOf (high 8)),.copy (flag (!back) i)]
def keys (v : State) (value : Word) : Fin 3 → Word :=
  ![bankRegs v 6,bankRegs v 8,value]
def header : Fin 1 → Source Saved := fun _ => .copy (Fin.castAdd 3 (portOf (high 0)))
def headKey (z : SiteData) : Fin 1 → Word := fun _ => .ptr z.addr

def save (side back : Bool) (i : Fin 24) : Routine Saved 10 :=
  .seq (Fin.castAdd 3 (portOf (port 27))) ((seek side i).bank 3)
    (.seq (Fin.castAdd 3 (portOf (port 27))) ((ifLost (!back) i).bank 3)
      (fill (targets back i)))

def collectNear (side back : Bool) (i : Fin 24) : Routine Header 10 :=
  .seq (Fin.castAdd 1 (Fin.castAdd 3 (portOf (port 27)))) (((seek side i).bank 3).bank 1)
    (.seq (Fin.castAdd 1 (Fin.castAdd 3 (portOf (port 27)))) (fill header)
      (((ifLost back i).bank 3).bank 1))

def saveTime (n : ℕ) := fetchTime + 1 + (checkedTime n + 1 + 2*3)
def nearTime (n : ℕ) := fetchTime + 1 + (2*1 + 1 + checkedTime n)

variable {i : Fin 24} {flags : Flags}

theorem save_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (at_ : w.sites[i.val]? = some z) (bit : w.Decides z (!back) (flags (pos (!back) i)))
    (r : Fin R_tp → Word) (d : Fin 3 → Word) :
    let x := copied t w.a.pivot
    ∃ v, (save b back i).Runs ((((x.extend r).extend flags)).extend d)
      ((bank x v flags).extend (keys v (flags (pos (!back) i)))) (saveTime xs.length) x.size ∧
      (flags (pos (!back) i) = .nil → ∀ᶠ τ in levels, Located w τ z (!back) v) := by
  intro x
  obtain ⟨u,first,args⟩ := seek_runs a mem at_ r flags
  obtain ⟨v,second,_,ok⟩ := ifLost_runs a mem bit args
  have src : Load (bank x v flags) (targets back i) (keys v (flags (pos (!back) i))) := by
    intro j
    fin_cases j
    · exact (arg x v flags (high 6)).symm
    · exact (arg x v flags (high 8)).symm
    exact (read_flag ..).symm
  have call := Routine.seq_runs (Fin.castAdd 3 (portOf (port 27))) ((ifLost (!back) i).bank_runs d second)
    (fill_runs src d)
  exact ⟨v,(Routine.seq_runs _ ((seek b i).bank_runs d first) call).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl)),ok⟩

theorem near_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (at_ : w.sites[i.val]? = some z) (bit : w.Decides z back (flags (pos back i)))
    (r : Fin R_tp → Word) (d : Fin 3 → Word) (e : Fin 1 → Word) :
    let x := copied t w.a.pivot
    ∃ v, (collectNear b back i).Runs ((((x.extend r).extend flags).extend d).extend e)
      (((bank x v flags).extend d).extend (headKey z)) (nearTime xs.length) x.size ∧
      (flags (pos back i) = .nil → ∀ᶠ τ in levels, Located w τ z back v) := by
  intro x
  obtain ⟨u,first,args⟩ := seek_runs a mem at_ r flags
  obtain ⟨v,second,_,ok⟩ := ifLost_runs a mem bit args
  have src : Load ((bank x u flags).extend d) header (headKey z) := by
    intro j
    exact ((Banks.left_reg _ d _ _).trans ((arg x u flags (high 0)).trans args.2.1)).symm
  have call := Routine.seq_runs (Fin.castAdd 1 (Fin.castAdd 3 (portOf (port 27)))) (fill_runs src e)
    (((ifLost back i).bank 3).bank_runs (headKey z) ((ifLost back i).bank_runs d second))
  exact ⟨v,(Routine.seq_runs _ (((seek b i).bank 3).bank_runs e ((seek b i).bank_runs d first))
    call).mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl)),ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch

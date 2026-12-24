module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Setup
public import DCH.Unified.Merger.PhysMergerFinal.Classified
import Mathlib.Tactic

/-! Read a site and conditionally locate its inverted boundary, leaving the entire flag table unchanged. -/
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
abbrev Flags := Fin Count → Word


def portOf (i : Fin R_tp) : Fin TableWidth :=
  Fin.castAdd Count (Banks.right CopyWidth R_tp i)
def flag (back : Bool) (i : Fin 24) : Fin TableWidth := Banks.right Probe.Width Count (pos back i)
def bank (x : CopyMem) (s : State) (flags : Flags) : TableMem := (x.extend s.reg).extend flags
def work (c : Machine) : Routine TableWidth 10 :=
  (RegisterMap.program c (Banks.right CopyWidth R_tp)).bank Count
def seek (side : Bool) (i : Fin 24) : Routine TableWidth 10 :=
  .seq (portOf (port 27)) (loadCrossing.bank Count) (work (seekAt side i))
def fetchTime := 2*R_tp + 1 + seekFee

variable {i : Fin 24} {v : State} {flags : Flags}

theorem arg (x : CopyMem) (s : State) (flags : Flags) (i : Fin R_tp) :
    (bank x s flags).reg (portOf i) = s.reg i := by
  exact (Banks.left_reg ..).trans (Banks.right_reg ..)

theorem read_flag (x : CopyMem) (s : State) (flags : Flags) (back : Bool) (i : Fin 24) :
    (bank x s flags).reg (flag back i) = flags (pos back i) := Banks.right_reg ..

theorem work_runs {x : CopyMem} {c : Machine} {k : ℕ}
    (go : c.Runs s v k x.size) (hp : s.heap = x.heap) (hv : v.heap = s.heap) (flags : Flags) :
    (work c).Runs (bank x s flags) (bank x v flags) k x.size := by
  have call := Banks.right_runs (a:=x.reg) go
  rw [hv,hp] at call
  exact (RegisterMap.program c (Banks.right CopyWidth R_tp)).bank_runs flags call

theorem seek_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (at_ : w.sites[i.val]? = some z) (scratch : Fin R_tp → Word) (flags : Flags) :
    let x := copied t w.a.pivot
    ∃ v, (seek b i).Runs ((x.extend scratch).extend flags) (bank x v flags) fetchTime x.size ∧
      ProbeArgs w t z v := by
  intro x
  obtain ⟨v,run,eq,_,off|hit⟩ := a.seekAt_runs i
  · exact (off.2 _ at_ mem).elim
  obtain ⟨z',same,_,args⟩ := hit
  obtain rfl := Option.some.inj (same.symm.trans at_)
  have init := loadCrossing.bank_runs flags (a.loadCrossing_runs scratch)
  have next := work_runs (x:=x) run rfl eq flags
  exact ⟨v,(Routine.seq_runs (portOf (port 27)) init next).mono le_rfl (max_le le_rfl le_rfl),args⟩

def ifLost (back : Bool) (i : Fin 24) : Routine TableWidth 10 :=
  ifEq (flag back i) (portOf (high 15)) (work (setup back)) (.skip _ _)

def checkedTime (n : ℕ) := rate * (1+n) + 1

theorem ifLost_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (bit : w.Decides z back (flags (pos back i))) (args : ProbeArgs w t z s) :
    let x := copied t w.a.pivot
    ∃ v, (ifLost back i).Runs (bank x s flags) (bank x v flags) (checkedTime xs.length) x.size ∧
      v.heap = x.heap ∧ (flags (pos back i) = .nil → ∀ᶠ τ in levels, Located w τ z back v) := by
  intro x
  have nil : (bank x s flags).reg (portOf (high 15)) = .nil :=
    (arg ..).trans args.2.2.2.2.2.2.1
  by_cases lost : flags (pos back i) = .nil
  · rw [lost] at bit
    obtain ⟨v,run,hp,ok⟩ := setup_runs a mem bit args
    have size : s.size = x.size := congrArg (fun g : Heap => g.keys.card) args.1
    rw [size] at run
    have call := ifEq_true (Q:=.skip _ _) (((read_flag ..).trans lost).trans nil.symm)
      (work_runs run args.1 hp flags)
    exact ⟨v,call.mono le_rfl (max_le le_rfl le_rfl),hp.trans args.1,fun _ => ok⟩
  have ne : (bank x s flags).reg (flag back i) ≠ (bank x s flags).reg (portOf (high 15)) := by
    rw [nil,read_flag];exact lost
  exact ⟨s,(ifEq_false (P:=work (setup back)) ne (Routine.skip_runs _)).mono
    (Nat.add_le_add_right (Nat.zero_le _) _) (max_le le_rfl le_rfl),args.1,fun h => (lost h).elim⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch

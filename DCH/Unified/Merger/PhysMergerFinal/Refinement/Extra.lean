module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Cover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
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

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}

open Reverse (Entry Fits)
open Fusion (EndRows BandJob rightHalf)
variable {d d' : Arena} {x : Data} {sd : Bool} {en : Entry} {next : Word}

open Fusion (reg_saved)
open FrontWire (loadList loadList_runs)
variable {e : Cross w τ} {east : Bool}

def writeEntry (pr : Routine R_tp 10) : Routine (Whole + R_tp) 10 :=
  RegisterMap.program pr (Banks.right Whole R_tp)

def cuts := writeEntry (blockCuts.toRoutine (port 27))

def install := fun back => Routine.seq (port 27) (copyPair.toRoutine (port 27))
  ((cover back).toRoutine (port 27))

def half (i : Fin 24) (back : Bool) : Routine (Whole + R_tp) 10 :=
  .seq (Banks.right Whole R_tp (port 27)) (reread i back) (writeEntry (install back))

theorem active_store (a : Fin Whole → Word) (v : State) :
    active (Banks.store a v.reg v.heap) = v := by
  apply (Store.mk.injEq ..).mpr
  exact ⟨funext fun i => Banks.right_reg _ _ _ i,rfl⟩

theorem Added.extra (add : Added x sd s v next en)
    (heap : s.heap = d.heap) (bank : saved s = saved (active d))
    (cursor : s.reg (port 0) = (active d).reg (port 0)) :
    Extra x sd d (Banks.store d.base.reg v.reg v.heap) next en := by
  refine ⟨?_,by rw [active_store,add.bank,bank],by rw [active_store,add.cursor,cursor],
    ?_,add.link,add.live⟩
  · exact funext fun i => Banks.left_reg _ _ _ i
  rw [←heap];exact add.region

theorem cuts_runs (x : Data) (sd : Bool) (head : saved (active d) (arg 3) = next) :
    ∃ t z, cuts.Runs d t 100 (d.size+4) ∧ Extra x sd d t next (.cuts z) := by
  obtain ⟨v,z,go,add⟩ := blockCuts_runs x sd head
  have run := Banks.right_runs (a:=d.base.reg) go
  rw [show Banks.store d.base.reg d.extra d.heap = d from Store.extend_base d] at run
  exact ⟨_,z,run,add.extra rfl rfl rfl⟩

theorem half_runs (look : Observed w τ r i back e) (eq : d.base.base.base.base.reg = r.reg)
    (inc : Contains w.ext d.heap) (head : saved (active d) (arg 3) = next) (X : ℝ) :
    ∃ t en, (half i back).Runs d t 100 (d.size+4) ∧ Extra w.data (!b) d t next en ∧
      Fits τ (if back then .reversed (.equality e) (.cut X) else .reversed (.cut X) (.equality e)) en := by
  obtain ⟨s,u,q,go,heap,bank,cursor,sup,res⟩ := reread_runs look eq inc
  obtain ⟨v,i₀,j,k,make,pair⟩ := copyPair_runs sup
  obtain ⟨t,en,attach,add,fit⟩ := cover_runs pair res ((congrFun bank _).trans head) X
  have len : v.size = s.size + 3 := pair.region.cardinality.trans (Nat.add_comm ..)
  have size : s.size = d.size := congrArg (fun h : Heap => h.keys.card) heap
  have ok : (install back).Runs s t 48 (d.size+4) := (Routine.seq_runs _ make attach).mono
    le_rfl (max_le (by omega) (by omega))
  have run := Banks.right_runs (a:=d.base.reg) ok
  rw [heap] at run
  exact ⟨_,en,(Routine.seq_runs _ go run).mono (by decide) (max_le (by omega) le_rfl),
    add.extra heap bank cursor,fit⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

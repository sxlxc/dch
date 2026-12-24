module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.CutBlock
public import DCH.Unified.Merger.TwoPhaseEngine.FrontProbe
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


def wires (i : Fin 24) (back : Bool) (j : Fin R_tp) : Fin Whole :=
  let off : Fin 4 := if j = port 1 then (if back then 1 else 0)
    else if j = port 2 then (if back then 0 else 1) else 2
  Fin.castAdd Count (Fin.castAdd R_tp (Fin.castAdd R_tp
    (Banks.right Launch.Width Launch.Words (index (pos back i) off))))

def reread (i : Fin 24) (back : Bool) : Routine (Whole+R_tp) 10 :=
  loadList (fun j => .copy (wires i back j)) [port 1,port 2,port 3]

def Supplied (s : State) (q : Exact.Query) (east : Bool) :=
  s.reg (port 1) = .ptr q.a.cache ∧ s.reg (port 2) = .ptr q.b.cache ∧
    s.reg (port 3) = .ptr (far east q).cache ∧ Wing.Backlink s.heap (far east q)

theorem reread_runs (look : Observed w τ r i back e)
    (eq : d.base.base.base.base.reg = r.reg) (inc : Contains w.ext d.heap) :
    ∃ v s : State, ∃ q, (reread i back).Runs d (Banks.store d.base.reg v.reg d.heap) 6 d.size ∧
      v.heap = d.heap ∧ saved v = saved (active d) ∧ v.reg (port 0) = (active d).reg (port 0) ∧
      Supplied v q (!back) ∧
      Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q := by
  obtain ⟨s,q,hold,res⟩ := look
  let val := fun j => d.base.reg (wires i back j)
  let v : State := ⟨fun j => if j ∈ [port 1,port 2,port 3] then val j else d.extra j,d.heap⟩
  have ok : Load d.base (fun j => .copy (wires i back j)) val := fun _ => rfl
  have go := loadList_runs ok [port 1,port 2,port 3] d.extra
  rw [Store.extend_base] at go
  refine ⟨v,s,q,go,rfl,?_,?_,?_,res⟩
  · funext i;simp [v,reg_saved,apart,active]
  · simp +decide [v,active]
  have addr (j : Fin 4) : d.base.reg (Fin.castAdd Count (Fin.castAdd R_tp (Fin.castAdd R_tp
      (Banks.right Launch.Width Launch.Words (index (pos back i) j))))) =
      bankRegs s (Launch.cell j) :=
    (congrFun eq (Banks.right Launch.Width Launch.Words (index (pos back i) j))).trans (hold j)
  have mem : far (!back) q ∈ w.data.lane b := by cases back;exact res.second.1;exact res.second.2
  obtain ⟨c,lk,_,_,_,ptr⟩ := front_cache w.post inc b _ mem
  obtain ⟨ha,hb,hc,_⟩ := res.bank.1
  refine ⟨?_,?_,?_,c,lk,ptr⟩
  · simp +decide only [v,ite_true,val,wires,addr]
    cases back
    · exact ha
    exact hb
  · simp +decide [v,val,wires,addr]
    cases back
    · exact hb
    exact ha
  · simp +decide [v,val,wires,addr]
    cases back <;> exact hc

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Pass
import Mathlib.Tactic

/-! The low end is processed first if inverted. A surviving low hit is
followed by an upper trim only when that end was also inverted. A saved
queue head survives both splitter calls, including their scratch registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


def save : Machine := (Step.copy (F:=10) (high 16) (high 24)).toRoutine (port 27)
def restore : Machine := (Step.copy (F:=10) (high 24) (high 16)).toRoutine (port 27)
def switchEnd : Machine := (Step.seqList (F:=10) [
  .copy (high 20) (high 6),.copy (high 21) (high 7),.copy (high 22) (high 8),
  .copy (high 23) (high 9)]).toRoutine (port 27)

def withHead (s : State) := s.put (high 24) (bankRegs s 16)
def restoredHead (s : State) := s.put (high 16) (bankRegs s 24)
def switched (s : State) := (((s.put (high 6) (bankRegs s 20)).put (high 7)
  (bankRegs s 21)).put (high 8) (bankRegs s 22)).put (high 9) (bankRegs s 23)

def again (side : Bool) : Machine :=
  .seq (port 27) switchEnd (.seq (port 27) (onHitAny (!side) true) restore)

def afterLow (side : Bool) : Machine :=
  ifEq (high 6) (high 15) (.skip _ _) (ifEq (high 19) (high 15) (again side) restore)

def fromLow (side : Bool) (i : Fin 24) : Machine :=
  .seq (port 27) (anyBranch side false i) (afterLow side)

def fromHigh (side : Bool) (i : Fin 24) : Machine :=
  .seq (port 27) switchEnd (.seq (port 27) (anyBranch side true i)
    (ifEq (high 6) (high 15) (.skip _ _) restore))

def process (side : Bool) (i : Fin 24) : Machine :=
  .seq (port 27) save (ifEq (high 18) (high 15) (fromLow side i)
    (ifEq (high 19) (high 15) (fromHigh side i) (.skip _ _)))

theorem save_runs (s : State) : save.Runs s (withHead s) 1 s.size :=
  (Step.sound (.copy (high 16) (high 24)) _ rfl).1

theorem restore_runs (s : State) : restore.Runs s (restoredHead s) 1 s.size :=
  (Step.sound (.copy (high 24) (high 16)) _ rfl).1

theorem switch_runs (s : State) : switchEnd.Runs s (switched s) 7 s.size := by
  let step : Step R_tp 10 := .seqList [
    .copy (high 20) (high 6),.copy (high 21) (high 7),
    .copy (high 22) (high 8),.copy (high 23) (high 9)]
  have read : step.exec s = some (switched s) := by
    simp (disch := apply Fusion.slots_ne;decide)
      [step,Step.seqList,Step.exec,high,bankRegs,switched,Fusion.reg_saved,Store.put]
  exact (Step.sound _ _ read).1

theorem save_other {j : Fin 32} (s : State) (ne : j ≠ 24) :
    bankRegs (withHead s) j = bankRegs s j := by
  have diff : slot (laneReg j) ≠ slot (laneReg 24) :=
    Fusion.slots_ne (fun e => ne (Fin.ext e))
  simp [bankRegs,Fusion.reg_saved,withHead,Store.put,high,diff]

theorem save_head (s : State) : bankRegs (withHead s) 24 = bankRegs s 16 := by
  change (withHead s).reg (high 24) = _
  simp [withHead,Store.put]

theorem restore_head (s : State) : bankRegs (restoredHead s) 16 = bankRegs s 24 := by
  change (restoredHead s).reg (high 16) = _
  simp [restoredHead,Store.put]

theorem switch_more (s : State) :
    bankRegs (switched s) 0 = bankRegs s 0 ∧ bankRegs (switched s) 15 = bankRegs s 15 ∧
    bankRegs (switched s) 16 = bankRegs s 16 ∧ bankRegs (switched s) 24 = bankRegs s 24 ∧
    bankRegs (switched s) 6 = bankRegs s 20 ∧ bankRegs (switched s) 7 = bankRegs s 21 ∧
    bankRegs (switched s) 8 = bankRegs s 22 ∧ bankRegs (switched s) 9 = bankRegs s 23 := by
  simp (disch := apply Fusion.slots_ne;decide)
    [high,bankRegs,switched,Fusion.reg_saved,Store.put]

theorem Prepared.saved (p : Prepared w z s) : Prepared w z (withHead s) := by
  constructor
  · exact (save_other s (by decide)).trans p.cur
  · exact (save_other s (by decide)).trans p.nil
  · rw [save_other s (by decide)]
    exact p.low
  · rw [save_other s (by decide)]
    exact p.highFlag
  · simp (disch := decide) only [save_other]
    exact p.west
  simp (disch := decide) only [save_other]
  exact p.east

theorem Prepared.second (p : Prepared w z s) (lost : bankRegs s 19 = .nil)
    (keep : Trim.Keep s v) : ∃ m, Scanned w z true (switched v) m := by
  obtain ⟨u,n,go,A,B,C,D⟩ := p.east lost
  obtain ⟨_,nil,_,_,q,r,l,d⟩ := switch_more v
  have bank (j : Fin 32) (h : laneReg j ≠ laneReg 16) (k : laneReg j ≠ laneReg 17) :
      bankRegs v j = bankRegs s j := keep _ h k
  refine ⟨n,restored go ?_ ?_ ?_ ?_ ?_⟩
  · exact nil.trans ((bank _ (by decide) (by decide)).trans p.nil)
  · exact q.trans ((bank _ (by decide) (by decide)).trans A)
  · exact r.trans ((bank _ (by decide) (by decide)).trans B)
  · exact l.trans ((bank _ (by decide) (by decide)).trans C)
  exact d.trans ((bank _ (by decide) (by decide)).trans D)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh

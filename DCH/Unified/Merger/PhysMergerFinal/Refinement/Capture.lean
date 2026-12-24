module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Pack
import Mathlib.Tactic

/-! Record both polarities of every old queue slot before the first retirement. -/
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


abbrev Roles := Fin Count → Word
def labels (b : Bool) : Fin Count → Routine Launch.Width 10 :=
  Fin.addCases (seekOnly b) (seekOnly (!b))

def roles (b : Bool) (ys : List SiteData) : Roles :=
  Fin.addCases (fun i : Fin 24 => Seek.target b ys[i.val]?)
    (fun i : Fin 24 => Seek.target (!b) ys[i.val]?)

theorem seek (a : Enclosed w t) (y : StoreAt)
    (before : (tableMem y).base.base.base = record t w.a.pivot)
    (side : Bool) (i : Fin 24) :
    ∃ d, (seekOnly side i).Runs y d selectTime t.size ∧ tableMem d = tableMem y ∧
      d.reg (regAt 0) = Seek.target side w.sites[i.val]? := by
  have head : y.base.reg (argReg (editArg 1)) = front w.addresses := by
    change (tableMem y).base.base.base.reg (recallArg 1) = _
    rw [before]
    change ((t.extend (oldKey w.a.pivot)).extend (oldFields w.a.pivot)).reg (recallArg 1) = _
    simp only [recallArg,Store.extend,Fin.addCases_left]
    exact a.head
  have hp : y.heap = t.heap := congrArg Store.heap before
  have work : Worklist y.heap w.sites := hp.symm ▸ a.writes.queue
  obtain ⟨d,run,keep,_,ptr⟩ := Launch.seekQueue_runs (y:=y) side i work head
  have eq : y.size = t.size := congrArg (fun h : Heap => h.keys.card) hp
  exact ⟨d,run.mono le_rfl eq.le,keep,ptr⟩

abbrev CaptureBoard := Store (StageWidth+R_tp) 10

def capture (b : Bool) : Routine ((StageWidth+R_tp)+Count) 10 :=
  tabulate (fun i => (((labels b i).bank Launch.Words).bank R_tp |>.bank R_tp))
    (Fin.castAdd R_tp (Fin.castAdd R_tp (Fin.castAdd Launch.Words (regAt 0))))

def captureTime := Count * (selectTime+3)

set_option maxRecDepth 4096 in
theorem capture_runs (a : Enclosed w t) (s : CaptureBoard)
    (before : (table s.base.base).base.base.base = record t w.a.pivot) (scratch : Roles) :
    ∃ d : CaptureBoard, (capture b).Runs (s.extend scratch) (d.extend (roles b w.sites)) captureTime t.size ∧
      table d.base.base = table s.base.base := by
  have size : s.size = t.size := congrArg (fun v => v.size) before
  have apply_ (y : CaptureBoard) (eq : table y.base.base = table s.base.base) (side : Bool) (i : Fin 24) :
      ∃ d : CaptureBoard, (((seekOnly side i).bank Launch.Words).bank R_tp |>.bank R_tp).Runs y d selectTime s.size ∧
        table d.base.base = table s.base.base ∧
        d.reg (Fin.castAdd R_tp (Fin.castAdd R_tp (Fin.castAdd Launch.Words (regAt 0)))) =
          Seek.target side w.sites[i.val]? := by
    have old : (table y.base.base).base.base.base = record t w.a.pivot := by rw [eq];exact before
    obtain ⟨d,call,keep,ptr⟩ := seek a y.base.base.base old side i
    have first := (seekOnly side i).bank_runs y.base.base.extra call
    rw [Store.extend_base] at first
    have second := ((seekOnly side i).bank Launch.Words).bank_runs y.base.extra first
    rw [Store.extend_base] at second
    have full := (((seekOnly side i).bank Launch.Words).bank R_tp).bank_runs y.extra second
    rw [Store.extend_base,size.symm] at full
    exact ⟨_,full,by rw [Store.base_extend,Store.base_extend,table,Store.base_extend]; exact keep.trans eq,
      (Banks.left_reg ..).trans ((Banks.left_reg ..).trans ((Banks.left_reg ..).trans ptr))⟩
  have start : table s.base.base = table s.base.base := rfl
  obtain ⟨u,go,keep,ret⟩ := tabulate_runs (inv:=fun y : CaptureBoard => table y.base.base = table s.base.base)
    (code:=fun i => (((labels b i).bank Launch.Words).bank R_tp |>.bank R_tp))
    (src:=Fin.castAdd R_tp (Fin.castAdd R_tp (Fin.castAdd Launch.Words (regAt 0))))
    (p:=fun i v => v = roles b w.sites i) (s:=s) (k:=selectTime) start
    (by
      intro y eq i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [labels,roles,Fin.addCases_left]; exact apply_ y eq b j
      simp only [labels,roles,Fin.addCases_right]; exact apply_ y eq (!b) j)
    scratch
  have id : u.base.extend (roles b w.sites) = u := by
    rw [←show u.extra = roles b w.sites from funext ret,Store.extend_base]
  exact ⟨u.base,by rw [id]; exact go.mono le_rfl size.le,keep⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

module
public import DCH.Unified.Merger.DisjointCoreBack.Stages
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Capture
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Solve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def operation (j : Fin 6) (d erase : Bool) : Step 32 10 :=
  let src := slot j (if d then 3 else 2)
  let dst := slot j (if d then 1 else 0)
  let put (k : Fin 32) := Step.ifEq src k .skip
    (.write src (PointerBridgeSearch.bypassField d) (if erase then 4 else k))
  .ifEq (slot j 3) 4 .skip
    (.ifEq src 1 .skip (.ifEq dst 1 (put (if d then 2 else 3)) (put dst)))

def cells := (List.finRange 6).flatMap fun j => [(j,false),(j,true)]

def batch (erase : Bool) : List (Fin 6 × Bool) → Step 32 10
  | [] => .skip
  | (j,d)::ls => .seq (operation j d erase) (batch erase ls)

def patch (erase : Bool) : Routine 32 10 := (batch erase cells).toRoutine 4

def repairActive : Routine (BridgeWidth + 32) 10 :=
  let w := Banks.right BridgeWidth 32
  .seq (w 4) (RegisterMap.program (patch false) w)
    (.seq (w 4) ((bridgeQueueCoreRoutine.bank 18).bank 32)
      (.seq (w 4) (RegisterMap.program (patch true) w)
        ((RegisterMap.program installBypassesCoreRoutine (Banks.right QueueWidth 18)).bank 32)))

/-- An empty log leaves the original search intact. A populated log adds
temporary shortcuts solely for the duration of the bridge queue. -/
def repairPatched : Routine (BridgeWidth + 32) 10 :=
  let w := Banks.right BridgeWidth 32
  ifEq (w 1) (w 4) (repairBridges.bank 32) repairActive

theorem repairPatched_empty {s t : Store BridgeWidth 10} {n A : ℕ}
    (run : repairBridges.Runs s t n A) :
    repairPatched.Runs (s.extend (fun _ => .nil)) (t.extend (fun _ => .nil)) (n+2000) A := by
  have go := repairBridges.bank_runs (fun _ : Fin 32 => Word.nil) run
  unfold repairPatched
  exact (ifEq_true (Q:=repairActive) (x:=Banks.right BridgeWidth 32 1)
    (y:=Banks.right BridgeWidth 32 4) (by rw [show s.extend _ = Banks.store s.reg
      (fun _ : Fin 32 => Word.nil) s.heap from rfl,Banks.right_reg,Banks.right_reg]) go).mono
        (by omega) (max_le run.input_size le_rfl)

open Filter

structure Resolved (x : Data) (g phy : Heap) (xs ys : List Event) : Prop where
  same : List.Forall₂ (fun e f => f.slot = e.slot ∧ f.row = e.row ∧
    f.query.sep = e.query.sep ∧ f.query.z = e.query.z ∧ contacts f = contacts e) xs ys
  nodes : ∀ v ∈ x.all, phy.lookup v.node = g.lookup v.node
  found : ∀ e ∈ ys, (∃ base pool, Schedule.Valid base pool [] e) ∧ Nonempty (LocalSearch.Clipped phy e) ∧
    ∀ᶠ τ in PerturbCmp.levels, Start.Bridge.Located x e τ

/-- Validity of the recorded physical path, together with its search model. -/
def Meter (p : Plan) (words : Words) (qs : List Ticket) (rs : List SearchResult) :=
  words = (fun _ => .nil) ∨ ∃ g phy,
    (patch false).Runs ⟨words,p.frame⟩ ⟨words,g⟩ 950 p.frame.keys.card ∧
    Nonempty (QueueInput ⟨p.start.reg,g⟩ (qs.map unpack) g phy) ∧ List.Forall₂ Sound qs rs ∧
    Resolved p.x g phy p.events (qs.map unpack)

/-- A temporary index on frame cells with a restoration proof for every
successful execution. The order and physical dividers are unchanged. -/
def Patchable (p : Plan) (words : Words) :=
  words 1 ≠ words 4 ∧ p.start.heap = p.frame ∧ ∃ g phy es,
    (patch false).Runs ⟨words,p.frame⟩ ⟨words,g⟩ 950 p.frame.keys.card ∧
    g.keys = p.frame.keys ∧ Nonempty (QueueInput ⟨p.start.reg,g⟩ es g phy) ∧
    es.map Event.slot = p.events.map Event.slot ∧ dividers es = dividers p.events ∧
    Wiring p.x p.frame es p.jobs ∧ Resolved p.x g phy p.events es ∧
    ∀ qs rs k, Drained es g k qs rs → ∃ h,
      (patch true).Runs ⟨words,k⟩ ⟨words,h⟩ 950 k.keys.card ∧ Drained es p.frame h qs rs

end DCH.Unified.Merger.PhysMergerFinal.Cost

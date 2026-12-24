module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Common
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Sweep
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

open Refresh (Aligned Parcel Packet Working Keys Walls)
open Launch (oldInner edited family)
open Mixed.Sweep (Item sites Input)
open TieBookWrapper (volume)
variable {v₀ : State} {plans : List (Packet w τ)}

open Launch (oldInner edited family)
open GuardWindowBridge.Schedule (Event)
open Mixed.Sweep (resume)
open DisjointCoreTwoPhase (arg)
variable {outcome : WideMem} {j : ℕ}


set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def update (b : Bool) : Routine (StageWidth + R_tp) 10 :=
  .seq (Banks.right StageWidth R_tp (port 27)) (FrontWire.fill Launch.ports)
    (RegisterMap.program (Fixed.sweep b) (Banks.right StageWidth R_tp))

def updateTime (xs : List Point) := 2*R_tp + 1 + Fixed.sweepRate * (1+xs.length)

theorem update_runs (res : Refreshed a r regs prior n) (scratch : Register) :
    ∃ v : State, ∃ rows, (update b).Runs ((r.extend regs).extend scratch)
      (Banks.store (r.extend regs).reg v.reg v.heap) (updateTime xs) r.size ∧
      Prepared a r regs v.heap rows n ∧ v.heap.keys = r.heap.keys := by
  obtain ⟨setup,src,work,small⟩ := res.setup scratch
  obtain ⟨west,east,zero,head⟩ := Launch.arguments_regs w r.heap prior
  obtain ⟨v,rows,go,ok⟩ := Fixed.sweep_runs ⟨west,east,zero⟩ head src work small
  have tail := Banks.right_runs (a:=(r.extend regs).reg) go
  exact ⟨v,rows,(Routine.seq_runs _ setup tail).mono le_rfl (max_le le_rfl le_rfl),
    ⟨prior,v,res,ok,rfl⟩,ok.keys⟩

def visit (b : Bool) : Routine (StageWidth + Wide) 10 :=
  .seq (Fin.castAdd Wide (helper 16)) (FrontWire.fill ports)
    (RegisterMap.program (Forward.resume b) (Banks.right StageWidth Wide))

theorem visit_runs (ok : Prepared a r regs g rows n)
    (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (c : Conditions w)
    (search : Bool → MergerBands.Update.Query)
    (room : g.keys.card + 24*itemRate*(volume I + xs.length) ≤ limit) (scratch : Fin Wide → Word) :
    ∃ k, ∃ outcome : WideMem, (visit b).Runs (Banks.store (r.extend regs).reg scratch g)
      (Banks.store (r.extend regs).reg outcome.reg outcome.heap) (2*Wide+1+k) limit ∧
      ∀ᶠ τ in PerturbCmp.levels, Nonempty (Pass a g rows τ outcome k) := by
  obtain ⟨k,outcome,go,after_⟩ := ok.common edit legal c search room
  have head := ok.head
  obtain ⟨⟨_,_,res,_⟩⟩ := ok
  have setup := load a res.book (regs:=regs) (rows:=rows) head g scratch
  have tail := Banks.right_runs (a:=(r.extend regs).reg) go
  exact ⟨k,outcome,(Routine.seq_runs _ setup tail).mono le_rfl
    (max_le (le_trans (Nat.le_add_right ..) room) le_rfl),after_⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

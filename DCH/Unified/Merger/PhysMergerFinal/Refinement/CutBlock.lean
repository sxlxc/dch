module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Arena
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateLayout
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
def dummy (i : ℕ) : BoundRec :=
  ⟨i,.equality,⟨i,none,i,i,false,⟨(0,0),.demoted⟩,none,none⟩,none⟩

def pairCuts (a b j : ℕ) : SiteData :=
  ⟨j,dummy b,dummy a,.nil,[],[],0,∅,none,false,false,false,false⟩

def blockCuts : Step R_tp 10 := .seqList [
  .const 0 (port 1),
  .alloc (port 2),.write (port 2) 0 (port 1),.write (port 2) 1 (port 2),.write (port 2) 4 (port 2),
  .alloc (port 3),.write (port 3) 0 (port 1),.write (port 3) 1 (port 3),.write (port 3) 4 (port 3),
  .alloc (port 4),.write (port 4) 1 (slot (arg 3)),.write (port 4) 2 (port 3),
  .write (port 4) 3 (port 2),.write (port 4) 6 (port 1),.write (port 4) 7 (port 4),
  .copy (port 4) (slot (arg 3))]

theorem base_region (f : Heap) : Region f f [] :=
  ⟨by simp,by simp,by simp,fun _ _ h => h⟩

theorem bank_head (s : State) (i : ℕ) :
    saved (s.put (slot (arg 3)) (.ptr i)) =
      Function.update (saved s) (arg 3) (.ptr i) := by
  funext j
  by_cases e : j = arg 3
  · subst j; simp [reg_saved,Store.put]
  simp only [reg_saved,Store.put,Function.update_of_ne e,
    Function.update_of_ne (Fusion.slots_ne (fun h => e (Fin.ext h)))]

structure Added (x : Data) (sd : Bool) (s t : State) (next : Word) (en : Entry) : Prop where
  bank : saved t = Function.update (saved s) (arg 3) (.ptr en.addr)
  cursor : t.reg (port 0) = s.reg (port 0)
  region : Region t.heap s.heap en.ids
  link : t.heap.lookup en.addr = some (en.row next)
  live : Entry.live x sd t.heap en

theorem blockCuts_runs (x : Data) (sd : Bool) (head : saved s (arg 3) = next) :
    ∃ t z, (blockCuts.toRoutine (port 27)).Runs s t 100 (s.size+4) ∧
      Added x sd s t next (.cuts z) := by
  let a := s.heap.keys.sup Nat.succ
  let ha := s.heap.insert a (boundRow (dummy a))
  let b := ha.keys.sup Nat.succ
  let hb := ha.insert b (boundRow (dummy b))
  let j := hb.keys.sup Nat.succ
  let z := pairCuts a b j
  let c := siteRow z .nil next (.ptr j)
  let u := (((s.put (port 1) (.scalar 0)).put (port 2) (.ptr a)).put (port 3) (.ptr b)).put
    (port 4) (.ptr j)
  let t : State := ⟨(u.put (slot (arg 3)) (.ptr j)).reg,hb.insert j c⟩
  have row (k : ℕ) : Function.update (Function.update (Function.update
      (fun _ : Fin 10 => Word.nil) 0 (.scalar 0)) 1 (.ptr k)) 4 (.ptr k) = boundRow (dummy k) := by
    funext i;fin_cases i <;> rfl
  have fresh : j ∉ hb := FingerTree24Mut.fresh_notMem_heap _
  have ex : blockCuts.exec s = some t := by
    rw [reg_saved] at head
    simp +decide [blockCuts,Step.seqList,Step.exec,Store.put,head,row,t,u,j,hb,b,ha,a]
    congr 1
    funext i;fin_cases i <;> simp [c,z,pairCuts,siteRow,SiteData.flags,dummy,j,hb,b,ha,a]
  have fa : a ∉ s.heap := FingerTree24Mut.fresh_notMem_heap _
  have fb : b ∉ ha := FingerTree24Mut.fresh_notMem_heap _
  have reg : Region t.heap s.heap [j,b,a] :=
    (((base_region _).insert fa (boundRow (dummy a))).insert fb (boundRow (dummy b))).insert fresh c
  have keep := Divide.include_insert fresh c
  have hold := Divide.include_insert fb (boundRow (dummy b))
  have bank : saved u = saved s := by
    funext i;simp only [u,reg_saved,Store.put,Function.update_of_ne (apart _ _)]
  refine ⟨t,z,(Step.sound _ _ ex).1.mono (by decide) (by change s.size + 3 ≤ _;omega),
    (bank_head u j).trans (by rw [bank];rfl),?_,?_,Finmap.lookup_insert ..,rfl,rfl,?_,?_⟩
  · simp +decide [t,u,Store.put]
  · simpa [Entry.ids,z,pairCuts,SiteData.ids,dummy] using reg
  · exact ⟨keep _ _ (Finmap.lookup_insert ..),by simp [z,pairCuts,dummy]⟩
  exact ⟨keep _ _ (hold _ _ (Finmap.lookup_insert ..)),by simp [z,pairCuts,dummy]⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

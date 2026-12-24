module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Recall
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


def copyPair : Step R_tp 10 := .seqList [
  .read (port 3) 6 (port 4),.const 0 (port 5),
  .alloc (port 6),.write (port 6) 0 (port 1),.write (port 6) 1 (port 2),
  .alloc (port 7),.write (port 7) 0 (port 5),.write (port 7) 1 (port 3),
  .write (port 7) 2 (port 6),.write (port 7) 4 (port 4),
  .alloc (port 8),.write (port 8) 0 (port 5),.write (port 8) 1 (port 8),
  .write (port 8) 4 (port 8)]

structure CopiedPair (s v : State) (q : Exact.Query) (east : Bool) (i j k : ℕ) : Prop where
  bank : saved v = saved s
  cursor : v.reg (port 0) = s.reg (port 0)
  addr : v.reg (port 4) = .ptr (far east q).addr
  eqPtr : v.reg (port 7) = .ptr j
  cutPtr : v.reg (port 8) = .ptr k
  region : Region v.heap s.heap [k,j,i]
  bound : v.heap.lookup j = some (boundRow (descriptor east q i j))
  line : v.heap.lookup i = some (lineRow (reflected q i))
  cut : EndRows v.heap (dummy k)

theorem copyPair_runs (sup : Supplied s q east) :
    ∃ v i j k, (copyPair.toRoutine (port 27)).Runs s v 27 (s.size+3) ∧
      CopiedPair s v q east i j k := by
  obtain ⟨a,b,c,_,lk,ptr⟩ := sup
  let i := s.heap.keys.sup Nat.succ
  let hi := s.heap.insert i (lineRow (reflected q i))
  let j := hi.keys.sup Nat.succ
  let hj := hi.insert j (boundRow (descriptor east q i j))
  let k := hj.keys.sup Nat.succ
  let u := (((s.put (port 4) (.ptr (far east q).addr)).put (port 5) (.scalar 0)).put
    (port 6) (.ptr i)).put (port 7) (.ptr j)
  let v : State := ⟨(u.put (port 8) (.ptr k)).reg,hj.insert k (boundRow (dummy k))⟩
  have fi : i ∉ s.heap := FingerTree24Mut.fresh_notMem_heap _
  have fj : j ∉ hi := FingerTree24Mut.fresh_notMem_heap _
  have fk : k ∉ hj := FingerTree24Mut.fresh_notMem_heap _
  have ln : Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0
      (.ptr q.a.cache)) 1 (.ptr q.b.cache) = lineRow (reflected q i) := by
    funext l;fin_cases l <;> rfl
  have bd : Function.update (Function.update (Function.update (Function.update
      (fun _ : Fin 10 => Word.nil) 0 (.scalar 0)) 1 (.ptr (far east q).cache)) 2
      (.ptr i)) 4 (.ptr (far east q).addr) = boundRow (descriptor east q i j) := by
    funext l;fin_cases l <;> rfl
  have ex : copyPair.exec s = some v := by
    dsimp only [i] at ln
    dsimp only [j,hi,i] at bd
    simp +decide [copyPair,Step.seqList,Step.exec,Store.put,a,b,c,lk,ptr,ln,bd,v,u,k,hj,j,hi,i]
    congr 1
    funext l;fin_cases l <;> rfl
  have keep := Divide.include_insert fk (boundRow (dummy k))
  have hold := Divide.include_insert fj (boundRow (descriptor east q i j))
  refine ⟨v,i,j,k,(Step.sound _ _ ex).1,?_,?_,?_,?_,?_,?_,keep _ _ (Finmap.lookup_insert ..),
    keep _ _ (hold _ _ (Finmap.lookup_insert ..)),Finmap.lookup_insert ..,by simp [dummy]⟩
  · funext l;simp only [v,u,reg_saved,Store.put,Function.update_of_ne (apart _ _)]
  · simp +decide [v,u,Store.put]
  · simp +decide [v,u,Store.put]
  · simp +decide [v,u,Store.put]
  · simp +decide [v,Store.put]
  exact (((base_region _).insert fi (lineRow (reflected q i))).insert fj
    (boundRow (descriptor east q i j))).insert fk (boundRow (dummy k))

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

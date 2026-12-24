module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.CopyPair
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFootprint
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

variable {i₀ j₀ k₀ : ℕ}

def capJob (back : Bool) (a : ℕ) (bound cut : BoundRec) : Entry :=
  if back then .left ⟨a,bound,cut,.ptr bound.vertex.addr,.nil⟩ cut else .right a cut bound

def cover (back : Bool) : Step R_tp 10 :=
  if back then .seqList [
    .alloc (port 9),.write (port 9) 0 (port 4),.write (port 9) 1 (slot (arg 3)),
    .write (port 9) 2 (port 7),.write (port 9) 3 (port 8),.write (port 9) 7 (port 7),
    .write (port 9) 8 (port 7),.copy (port 9) (slot (arg 3))]
  else .seqList [
    .alloc (port 9),.write (port 9) 1 (slot (arg 3)),
    .write (port 9) 2 (port 8),.write (port 9) 3 (port 7),.write (port 9) 7 (port 8),
    .write (port 9) 8 (port 9),.copy (port 9) (slot (arg 3))]

theorem cover_runs {u : State} (pair : CopiedPair s v q (!back) i₀ j₀ k₀)
    (res : Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e u q)
    (head : saved s (arg 3) = next) (X : ℝ) :
    ∃ t en, ((cover back).toRoutine (port 27)).Runs v t 20 (v.size+1) ∧
      Added w.data (!b) s t next en ∧
      Fits τ (if back then .reversed (.equality e) (.cut X) else .reversed (.cut X) (.equality e)) en := by
  let a := v.heap.keys.sup Nat.succ
  let bound := descriptor (!back) q i₀ j₀
  let en := capJob back a bound (dummy k₀)
  let p := v.put (port 9) (.ptr a)
  let t : State := ⟨(p.put (slot (arg 3)) (.ptr a)).reg,v.heap.insert a (en.row next)⟩
  have ptr : v.reg (slot (arg 3)) = next := (congrFun pair.bank _).trans head
  have fresh : a ∉ v.heap := FingerTree24Mut.fresh_notMem_heap _
  have ex : (cover back).exec v = some t := by
    cases back <;>
      simp +decide [cover,Step.seqList,Step.exec,Store.put,ptr,pair.addr,pair.eqPtr,pair.cutPtr,t,p,a] <;>
      congr 1 <;> funext l <;> fin_cases l <;> rfl
  have keep := Divide.include_insert fresh (en.row next)
  have res' : Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane (!(!b)))
      (edited w τ) e u q := by rw [Bool.not_not];exact res
  obtain ⟨anch,face⟩ := Reverse.inward (base:=t.heap) res' (z:=bound) rfl
    (keep _ _ pair.line) (keep _ _ pair.bound)
  have cut := pair.cut.mono keep
  have region := pair.region.insert fresh (en.row next)
  have bank : saved p = saved s := by
    rw [←pair.bank]
    funext i;simp only [p,reg_saved,Store.put,Function.update_of_ne (apart _ _)]
  have addr : en.addr = a := by cases back <;> rfl
  refine ⟨t,en,(Step.sound _ _ ex).1.mono (by cases back <;> decide)
      (by cases back <;> exact le_rfl),⟨(bank_head p a).trans (by rw [bank,addr]),?_,?_,?_,?_⟩,?_⟩
  · simp +decide [t,p,Store.put,pair.cursor]
  · cases back
    · exact region
    exact region.perm (.cons a (List.perm_middle (a:=k₀) (l₁:=[j₀,i₀]) (l₂:=[])).symm)
  · rw [addr];exact Finmap.lookup_insert ..
  · cases back
    · exact ⟨cut,anch⟩
    exact ⟨anch,cut⟩
  cases back
  · exact .right face
  exact .left face

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement

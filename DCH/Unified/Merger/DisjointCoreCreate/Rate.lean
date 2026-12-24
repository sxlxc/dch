module
public import DCH.Unified.Merger.DisjointCoreCreate.HullReport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerReplace (allowance unitPrice factor)
open SymbolicCreate
open MergerBands
open TieBookWrapper (volume)

theorem predicateRate :
    predClock polyCmpX + predClock polyOrient + createShortcutsUnitClock ≤ 2*unitPrice := by
  have a : predClock polyCmpX ≤ symCmpXClock := by
    unfold symCmpXClock symCmpXCaseClock
    omega
  have b : symCmpXClock ≤ createShortcutsUnitClock := by
    unfold createShortcutsUnitClock gapScanUnitClock gapStepClock
    omega
  have c : createShortcutsUnitClock ≤ Renew.localRate := by
    unfold Renew.localRate Renew.rate Renew.clock
    omega
  have d : predClock polyOrient ≤ SymbolicBridgeSearch.searchStepClock := by
    unfold SymbolicBridgeSearch.searchStepClock SymbolicBridgeSearch.dirClock
    omega
  have e : Update.rate factor+120 ≤ unitPrice := (allowance _).property
  unfold Update.rate at e
  omega

private theorem linear (a b c d e f g : ℕ) (h : a+b+c ≤ 2*d) (lo : g+120 ≤ d) :
    779+((a+40+2)+(b+50+2)*2+7)*8+76 ≤ 2048*(1+e+d+f) := by omega

theorem hullRate_bound : hullRate ≤ 2048*initUnit := by
  rw [hullRate,mergeCost,scanRate,Merge.rate,Sweep.rate,initUnit]
  exact linear _ _ _ _ _ _ (Update.rate factor) predicateRate (allowance _).property

theorem hullRate_core : hullRate ≤ C_core := by
  have a : 4096*initUnit ≤ initRate := by
    rw [initRate,initUnit];exact Subtype.property (allowance _)
  have b : initRate + extra_core*41 ≤ C_core := bound.property.2.2.2
  have := hullRate_bound
  omega

theorem createHull_core (d : DCH.JoinDelete.Physical.Directory) (I : Inputs) (s : Bank) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t r u h, createHullRoutine.Runs s t (hullRate*volume I) (C_core*volume I+f.keys.card) ∧
      (small t).reg 9 = .ptr r ∧ HullReport d r I u h ∧
      TieBookWrapper.Returned (TieBookWrapper.values d I ∅ u) t.heap h f ((small t).reg 0) I.visible := by
  obtain ⟨t,r,u,h,run,ptr,rep,out,_⟩ := createHull_runs d I s f a b legal heap ds left right
  exact ⟨t,r,u,h,run.mono le_rfl (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hullRate_core) _),ptr,rep,out⟩

end DCH.Unified.Merger.DisjointCoreCreate

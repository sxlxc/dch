module
public import DCH.Unified.Merger.DisjointCoreCreate.Selection
public import DCH.Unified.Merger.MergerInit.PairRecords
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

open MergerBands
open MergerInit.Family (v0 b0 cut unpack stop_cut)
open MergerInit (initialBands initialBands_spec source_pool)
open SymbolicCreate (SymShortcutList CreateRegs)
open TieBookWrapper (Split)

namespace Bands

def window (I : Inputs) (b : Bool) := Init.batch (MergerInit.source I (!b)) (initialBands I b)

structure Fresh (I : Inputs) (b : Bool) (f h : Heap) (w : Word) : Prop where
  rows : ∃ g ads, Split h g f ∧ Inventory g ads ∧
    g.keys.card = (cutPlan I (!b)).length ∧
    SymShortcutList h w (cutPlan I (!b)) ads ∧ rawShortcuts.owns w g ∧
    MergerInit.Selection.ListHeap 2 g w

theorem run_direction {s : Store Renew.Regs 10} {I : Inputs} {b : Bool} (legal : I.Legal)
    (src_ : Renew.Cursor s.heap (s.reg v0) (MergerInit.source I (!b)))
    (records : Gaps.Records s.heap (s.reg b0) (initialBands I b)) :
    ∃ t, Init.direction.Runs s t (((window I b).size+1)*Renew.localRate+4)
      (s.size+4*(window I b).size) ∧ Fresh I b s.heap t.heap (t.reg cut) := by
  obtain ⟨p,e,pv,pb⟩ := unpack s
  rw [← pv] at src_
  rw [← pb] at records
  obtain ⟨x,y,z,t,g,go,install,_⟩ := Init.direction_runs (m:=p.m) (d:=p.d)
    src_ records (source_pool I (!b)) (initialBands_spec legal b).1
  have start : Renew.args p.v p.m p.b p.d s.heap = s := (Store.mk.injEq ..).mpr ⟨e,rfl⟩
  rw [start] at go
  have hp := install.heap
  have sep := install.sep
  rw [Finmap.empty_union] at hp sep
  obtain ⟨ads,k,n,len,_,list,cells⟩ := install.shortcuts
  refine ⟨_,go,?_⟩
  change Fresh I b s.heap t.heap (Init.stop x y z t cut)
  rw [stop_cut]
  refine ⟨?_⟩
  unfold cutPlan;rw [Bool.not_not]
  exact ⟨g,ads,⟨hp,sep⟩,⟨k,by rw [k,List.toFinset_card_of_nodup n]⟩,len,list,
    cuts_own list hp k n,ads,k,n,list.1.symm ▸ Renew.cutSpine cells⟩

theorem room : 19+Renew.Regs ≤ R_core := by
  have le := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
    SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
  unfold R_core spare Renew.Regs
  unfold CertRefine.Color.R at le ⊢
  omega

def bankMap : Fin Renew.Regs ↪ Fin R_core :=
  (Fin.natAddEmb 19).trans (Fin.castLEEmb room)

theorem bankApart (i : Port) (j : Fin Renew.Regs) : bankMap j ≠ pin i := by
  intro e
  have v := congrArg Fin.val e
  change 19+j.val = i.val at v
  omega

def cutCode (b : Bool) : Code :=
  .seq (pin 8) (rCopy (pin (src (!b))) (bankMap v0))
    (.seq (pin 8) (rCopy (pin 13) (bankMap b0))
      (.seq (pin 8) (RegisterMap.program Init.direction bankMap) (rCopy (bankMap cut) (pin 15))))

end Bands

end DCH.Unified.Merger.DisjointCoreCreate

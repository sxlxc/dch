module

public import DCH.Unified.Merger.PhysMergerWindow.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit (source)
open MergerReplace.Search (node)
open SymbolicApply
namespace Roof

abbrev Width := 16 + ApplyRegs

def openRoof (side : Bool) : Routine Width 10 :=
  Banks.feed (Patch.splice side) applyShortcutsRoutine 0 applyPatchHeadReg

def closeRoof : Routine Width 10 := Repair.sweepRoof.bank ApplyRegs

def ticks (n : ℕ) := 32*n+56+applyLinearConst*(n+1)

variable {d : Directory} {dir phi lo : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {old frame : Rows 10}
    {s u : Mem} {a : Fin ApplyRegs → Word} {c : Update.Cache}
    {xs : List Patch.Entry} {v : Store ApplyRegs 10}
local notation "J" => I.replace side p L
local notation "pool" => I.points ∪ L.toFinset

/-- Keep both the roof and the loader's independent ownership head available
during re-establishment. The clipper may have released the center row. -/
theorem openRoof_runs (win : SplicedWindow d dir I loc phi side p L old frame s a c lo) :
    ∃ (u : Mem) (xs : List Patch.Entry) (v : Store ApplyRegs 10),
      let e := c.edit xs
      (openRoof side).Runs (Banks.store s.reg a s.heap) (Banks.store u.reg v.reg v.heap)
        (ticks xs.length) (s.size+L.length+2) ∧
      Update.Loaded side (some (node (source J side) lo))
        (some (node (source J side) (lo+1+L.length))) L (pool) s u a c xs ∧
      v.heap = e.heap u.heap ∧
      v.heap.keys = (u.heap.keys \ (dead c xs).toList.toFinset) \ c.roof.toFinset ∧
      PatchListRows v.heap (u.reg 0) xs ∧
      ∀ᶠ t in levels, Update.Applied e u.heap v.heap t := by
  obtain ⟨u,xs,loaded⟩ := win.load
  let e := c.edit xs
  have r := loaded.edit
  obtain ⟨v,go,eq,geom⟩ := applyShortcutsRoutine_sound (pool) (Update.prepared a u)
    e.patch e.c0 e.c1 e.c2 e.retired e.hdr r.points r.candidates r.first r.old
    r.header r.left r.mid r.right r.rows r.unique r.owns r.dis r.away r.outside r.bound
  have run := Banks.feed_runs (b:=a) 0 applyPatchHeadReg loaded.run go
  have le := loaded.run.output_size
  have len := loaded.bound
  change v.heap = (c.edit xs).heap u.heap at eq
  refine ⟨u,xs,v,run.mono (by
    unfold ticks
    change 32*xs.length+53+1+(1+1+applyLinearConst*(xs.length+1)) ≤ _
    omega) ?_,loaded,eq,?_,?_,geom⟩
  · change max _ (max u.size u.size) ≤ _
    omega
  · rw [eq,Update.Edit.heap,applyResultHeap,clipRoofHeap_keys,retireCenterHeap_keys,
      patchMarkedHeap_keys]
    rfl
  rw [eq]
  obtain ⟨g,_,_,_,chain⟩ := loaded.rows
  rw [(chain.stored (f:=g) (fun _ _ => id)).1]
  exact r.roof

/-- A read-only consumer may change the high registers. The final sweep
uses only the saved low bank and returns every temporary patch row. -/
theorem closeRoof_runs {left right : Option TaggedPoint}
    (loaded : Update.Loaded side left right L (pool) s u a c xs)
    (detached : c.header = none) (eq : v.heap = (c.edit xs).heap u.heap) :
    ∃ t, closeRoof.Runs (Banks.store u.reg v.reg v.heap) t (4*xs.length+5) v.size ∧
      t.heap = residual s.heap c xs ∧
      ∀ i, t.reg (Banks.right 16 ApplyRegs i) = v.reg i := by
  obtain ⟨g,heap,sep,_,chain⟩ := loaded.rows
  let m : Mem := ⟨u.reg,v.heap⟩
  let start := m.put (Arena.head 12) (m.reg 0)
  have path : PatchListRows start.heap (start.reg (Arena.head 12)) xs := by
    rw [show start.reg (Arena.head 12) = u.reg 0 by simp [start,m,Store.put],
      (chain.stored (f:=g) (fun _ _ => id)).1]
    change PatchListRows v.heap _ _
    rw [eq]
    exact loaded.edit.roof
  obtain ⟨t,free,out,_⟩ := Update.retireRoof_runs path
  have go : Repair.sweepRoof.Runs m t (4*xs.length+5) m.size :=
    (Routine.seq_runs 8 (rCopy_runs m 0 (Arena.head 12)) free).mono
      (by omega) (max_le le_rfl le_rfl)
  refine ⟨_,Repair.sweepRoof.bank_runs v.reg go,?_,fun i => Banks.right_reg ..⟩
  change t.heap = _
  change t.heap = Arena.clearedRows v.heap _ at out
  rw [out,eq,heap,swept detached chain sep]

end Roof

end DCH.Unified.Merger.PhysMergerWindow

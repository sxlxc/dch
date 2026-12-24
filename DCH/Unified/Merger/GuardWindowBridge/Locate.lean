module

public import DCH.Unified.Merger.GuardWindowBridge.Extract
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Front
open Removal

def move : Step 16 10 := .seqList [.copy 0 10,.copy 7 0,.copy 1 11,.clear 8]
def locate := Routine.seq 8 locateGuardWindowRoutine
  (.seq 8 (move.toRoutine 8) extractBypassesRoutine)

structure Source (s : Mem) (a : Damage) (xs : List Removal.Site) where
  stop : Word
  dir : ℕ
  row : CertRefine.Row
  left : Incident s.heap false (s.reg 0) (first stop xs)
  right : Incident s.heap true (s.reg 6) stop
  root : s.reg 9 = .ptr dir
  lookup : s.heap.lookup dir = some row
  index : Index a xs
  path : Path a s.heap (s.reg 1) stop xs
  unique : (xs.flatMap block).Nodup
  short : xs.length ≤ 24
  live : ∀ e ∈ tape a xs, e.origin.addr ∈ s.heap ∧ e.origin.addr ∉ xs.flatMap block

structure Removed (s : Mem) (a : Damage) (xs : List Removal.Site) (t : Mem) : Prop where
  keys : t.heap.keys = s.heap.keys \ ((picked a xs).map Removal.Bridge.addr).toFinset
  frame : ∀ i ∉ xs.flatMap block, t.heap.lookup i = s.heap.lookup i
  snap : Saved.Snapshot a t.heap (t.reg 6) (tape a xs)

theorem located {s : Mem} {a : Damage} {xs : List Removal.Site} (src : Source s a xs) :
    ∃ t, locate.Runs s t 1140 s.size ∧ Removed s a xs t := by
  obtain ⟨u,go,h,l,r,_,p,_⟩ :=
    locateGuardWindowRoutine_runs src.left src.right src.root src.lookup
  let v := (((u.put 10 (u.reg 0)).put 0 (u.reg 7)).put 11 (u.reg 1)).put 8 .nil
  have ev : move.exec u = some v := by simp +decide [move,Step.seqList,Step.exec,Store.put,v]
  obtain ⟨t,run,keys,_,_,snap,_,same,_⟩ := extractBypassesRoutine_runs (s:=v) src.index
    (z:=src.stop) (by simpa +decide [v,Store.put,h,p] using src.path) src.unique src.short
    (by simp +decide [v,Store.put,l]) (by simp +decide [v,Store.put,r])
    (by simp [v,Store.put]) (by simpa [v,Store.put,h] using src.live)
  have out := Routine.seq_runs 8 go (Routine.seq_runs 8 (Step.sound _ 8 ev).1 run)
  have eq : v.heap = s.heap := h
  rw [eq] at keys same
  exact ⟨t,out.mono (by decide) (by simp [v,Store.size,Store.put,h];rfl),keys,same,snap⟩

end Front

end DCH.Unified.Merger.GuardWindowBridge

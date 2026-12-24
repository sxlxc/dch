module

public import DCH.Hull.ChartGroupExtend
import Mathlib.Tactic

/-! Reclaim the complete queue including the reserved endpoint. Only
the field-zero links need to survive execution of the queued pairs. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

theorem Line.spine (q : Line m a xs) (hole : m.lookup a=some blank) :
    Arena.SpineAt (F:=4) 0 m (xs.map Cell.addr++[a]) := by
  induction xs with
  | nil => exact ⟨⟨_,hole,rfl⟩,trivial⟩
  | cons x xs ih =>
    obtain ⟨⟨row,rd,link,_⟩,rest⟩ := q
    refine ⟨⟨row,rd,?_⟩,ih rest⟩
    rw [link];cases xs <;> rfl

theorem Buffer.clear (ok : Buffer frame m xs a) :
    Arena.clearedRows m (xs.map Cell.addr++[a])=frame := by
  apply Finmap.ext_lookup
  intro i
  rw [Arena.clearedRows_lookup]
  split
  next hit => exact (Finmap.lookup_eq_none.mpr (ok.outside i hit)).symm
  next miss =>
    by_cases hi : i∈frame
    · exact ok.keep i hi
    · rw [Finmap.lookup_eq_none.mpr hi]
      exact Finmap.lookup_eq_none.mpr (fun h => (ok.span i h).elim hi miss)

def release : Code := Arena.sweepFrom 8 4 0

theorem release_runs (s : Mem) (ok : Buffer frame s.heap xs a)
    (start : s.reg 8=atHead xs a) (nil_ : s.reg 11=.nil) :
    ∃t,release.Runs s t (4*xs.length+5) s.size ∧ t.heap=frame ∧
      ∀ r : Fin 8,t.reg (Arena.port r)=s.reg (Arena.port r) := by
  obtain ⟨t,run,heap,_,_,keep⟩ := Arena.sweepFrom_runs (R:=8) 0 s _ ok.fresh
    (ok.line.spine ok.hole) (by rw [Arena.front_append];exact start) nil_
  exact ⟨t,run.mono (by simp;omega) le_rfl,heap.trans ok.clear,keep⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group

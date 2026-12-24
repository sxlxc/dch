module
public import DCH.Unified.Merger.PhysMergerFinal.Classified
public import DCH.Unified.Merger.PhysMergerFinal.Edit
import Mathlib.Tactic

/-! Reduction to repair of the actual open worklist. The original frame
remains the caller's property throughout. The prefix is paid for separately,
so the suffix may use the original credit exactly once. -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open PointerMachine DCH.Merger
open Merger.DisjointCore (R_core)
open Merger.DisjointCoreFront (PerturbedEdit Supplied)
open Merger.TieBookWrapper (Split volume)
open Merger.PhysMergerFinal
open Merger.SpineBack (Output)
open scoped Classical

/-- A repair always starts at a reachable state of the prefix. It must
finish both directions, return the report or new locator, and leave the
same root ready for any subsequent call. The prefix supplies the old pivot
fields and both inversion flags for each stationary site. Additional
registers are arbitrary. -/
structure SpineRepair where
  extra : ℕ
  C : ℕ
  code : Bool → Bool → Routine (Start.Probe.TableWidth + extra) 10
  runs : ∀ {D root I K u k h J G side p xs flip f} {s mid : Start.CursorMem},
    Ready D root I K u k h →
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg (Start.cursorArg 0) = .ptr (u p) →
    s.reg (Start.cursorArg 9) = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg (Start.cursorArg 1)) flip xs →
    (Start.prepare flip side).Runs s mid (Start.fullRate*(1+xs.length))
      (Start.space*(volume I + xs.length) + f.keys.card) →
    ∀ {out} (job : Start.Work root I J K G u side flip p xs h f s.base out),
    Nonempty (Start.Enclosed job mid) →
    ∀ y : Start.Probe.TableMem, y.base.base.base = Start.record mid job.a.pivot →
    Start.Probe.Reading job y →
    ∀ scratch : Fin extra → Word,
    ∃ t u' k' h' w, (code flip side).Runs (y.extend scratch) t w
      (C * (volume I + xs.length) + f.keys.card) ∧
      t.reg (Fin.castAdd extra (Start.editArg 9)) = .ptr root ∧
      Ready D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg (Fin.castAdd extra (Start.editArg 0))) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + C * (1 + xs.length + (I.report J).length)

namespace SpineRepair
variable (A : SpineRepair)

def program (flip side : Bool) :=
  Routine.seq (Fin.castAdd A.extra (Start.editArg 19)) ((Start.beginEdit flip side).bank A.extra)
    (A.code flip side)

theorem room : R_core ≤ Start.Probe.TableWidth + A.extra := Start.editRoom.trans (Nat.le_add_right ..)

def allowance (time space cost : ℕ) := max space (time + 1 + cost)
abbrev price := allowance Start.editRate Start.editSpace A.C

private theorem work {time space cost n m w k j : ℕ}
    (paid : w + j ≤ k + cost * (1+n+m)) :
    time*(1+n) + 1 + w + j ≤ k + allowance time space cost * (1+n+m) := by
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right ..)) _)
  nlinarith

private theorem memory {time space cost n f : ℕ} :
    max (space*n+f) (cost*n+f) ≤ allowance time space cost * n + f := by
  apply max_le
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left ..)) _
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((Nat.le_add_left ..).trans (le_max_right ..))) _

set_option maxRecDepth 4096 in
theorem edit : SpineEditRuns A.room A.price A.program := by
  intro D root I K u k h J G side p xs flip f s rep legal sp ptr top dir pkt
  obtain ⟨y,mid,out,job,go,_,run,post,record,bits⟩ :=
    Start.beginEdit_runs (s:=s.base) rep legal sp ptr top dir pkt
  obtain ⟨t,v,j,g,w,finish,root',after,result,keep,paid⟩ :=
    A.runs (s:=Start.initialState s.base) rep legal sp ptr top dir pkt run job post y record bits s.extra
  have first := (Start.beginEdit flip side).bank_runs s.extra go
  rw [Store.extend_base] at first
  have both := Routine.seq_runs (Fin.castAdd A.extra (Start.editArg 19)) first finish
  exact ⟨t,v,j,g,_,both.mono le_rfl (memory (time:=Start.editRate)),root',after,result,keep,
    work (time:=Start.editRate) (space:=Start.editSpace) paid⟩

end SpineRepair

end DCH.Unified

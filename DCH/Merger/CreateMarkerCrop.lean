module

public import DCH.Merger.MarkerSchedulePatch
import Mathlib.Tactic

/-! Restrict the marked row stream by local column tests. A surviving single exit is duplicated in the two slots, so it contributes a marker without a point gap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace MarkerRead
variable {x y z : Point} {w : Row} {us : List Row}

def keep (a b : ℝ) (p : Point) := decide (p.1∈Icc a b)

def keepPair (a b : ℝ) (pq : Point×Point) := decide (pq.1.1∈Icc a b ∧ pq.2.1∈Icc a b)

def crop (a b : ℝ) (u : Row) : List Row :=
  if u.last.1∈Icc a b then
    [⟨if u.first.1∈Icc a b then u.first else u.last,u.last,u.next.filter (keep a b)⟩]
  else if u.first.1∈Icc a b then [⟨u.first,u.first,none⟩] else []

theorem crop_length (a b : ℝ) (us : List Row) : (us.flatMap (crop a b)).length≤us.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have len : (crop a b u).length≤1 := by unfold crop;split_ifs <;> simp
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem crop_mem (w : Row) (a b : ℝ) (p : Point) :
    p∈(crop a b w).flatMap Row.columns ↔ p∈w.columns ∧ p.1∈Icc a b := by
  unfold crop
  split_ifs <;> simp only [Row.columns,List.mem_cons,List.not_mem_nil,or_false,List.flatMap_cons,
    List.flatMap_nil,List.append_nil] <;> grind

theorem crop_sorted (h : ShortcutGuardScan.Increasing w.columns) :
    ShortcutGuardScan.Increasing ((crop a b w).flatMap Row.columns) := by
  unfold crop
  split_ifs <;> first | exact h | simp [Row.columns,ShortcutGuardScan.Increasing]

theorem crop_runs (a b : ℝ) (u : Row) :
    (crop a b u).flatMap Row.runs=u.runs.filter (keepPair a b) := by
  have filter (x y : Point) :
      (emit x y).filter (keepPair a b)=
        if x.1∈Icc a b ∧ y.1∈Icc a b then emit x y else [] := by
    unfold emit
    split_ifs <;> simp_all [keepPair]
  obtain ⟨x,y,j⟩ := u
  cases j with
  | none =>
    by_cases xx : x.1∈Icc a b <;> by_cases yy : y.1∈Icc a b <;>
      simp [crop,xx,yy,Row.runs,filter,show ∀t,emit t t=[] by simp [emit]]
  | some z =>
    by_cases xx : x.1∈Icc a b <;> by_cases yy : y.1∈Icc a b <;> by_cases zz : z.1∈Icc a b <;>
      simp [crop,xx,yy,zz,Row.runs,filter,keep,Option.filter,show ∀t,emit t t=[] by simp [emit]]

theorem crop_inc (a b : ℝ) (h : ShortcutGuardScan.Increasing (us.flatMap Row.columns)) :
    ShortcutGuardScan.Increasing ((us.flatMap (crop a b)).flatMap Row.columns) := by
  induction us with
  | nil => exact List.Pairwise.nil
  | cons w us ih =>
    rw [List.flatMap_cons] at h
    rw [List.flatMap_cons,List.flatMap_append]
    obtain ⟨head,tail,step⟩ := List.pairwise_append.mp h
    refine List.pairwise_append.mpr ⟨crop_sorted head,ih tail,?_⟩
    intro x xm y ym
    obtain ⟨v,vm,vy⟩ := List.mem_flatMap.mp ym
    obtain ⟨t,tm,tv⟩ := List.mem_flatMap.mp vm
    exact step x ((crop_mem w a b x).mp xm).1 y (List.mem_flatMap.mpr
      ⟨t,tm,((crop_mem t a b y).mp (List.mem_flatMap.mpr ⟨v,tv,vy⟩)).1⟩)

end MarkerRead

end DCH.Merger

module

public import DCH.Merger.SearchSpineLostStore
import Mathlib.Tactic

/-! The two local walks and the updates they issue. Old cells are
read before release and the new cells after installation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

open Physical.PaperReplace.EqualityIndex LostEquality
variable {face other : EndRow}

variable {fields : Ref → EndRow} {ptr : Ref} {right : Bool} {terminal : Point}
local notation "hits_" => LostEquality.Entry Links.Ref

variable {reg : LostStore} {old fresh common : Tape} {us vs ws : Jobs} {h : Store}
  {newFaces : Ref → EndRow}

def restore (reg : LostStore) (g : Store) (fields : Ref → EndRow) (spent : Tape)
    (h : Store) (newFaces : Ref → EndRow) (issued : Tape) : TimeM ℕ LostStore := do
  TimeM.tick 4
  let retired ← readHits g fields spent
  let clear ← writeHits false reg retired
  let fresh ← readHits h newFaces issued
  writeHits true clear fresh

theorem hit_count (g : Store) (fields : Ref → EndRow) (xs : Tape) :
    (readHits g fields xs).ret.length≤2*xs.length := by
  rw [(read_hits ..).1]
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x tail ih =>
    have bound := hit_cost g fields x
    rw [local_cost,local_cost] at bound
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem restore_cost :
    (restore reg g fields old h newFaces fresh).time≤88*(old.length+fresh.length)+8 := by
  have left := hit_count g fields old
  have right := hit_count h newFaces fresh
  simp only [restore,TimeM.time_bind,TimeM.time_tick,(read_hits ..).2,write_cost]
  omega

def Registered (fields : Ref → EndRow) (g : Store) (xs : Tape) (reg : LostStore) :=
  Matches reg (xs.flatMap (hits g fields))

theorem Registered.update (start : Registered fields g xs reg)
    (before : xs.Perm (old++common)) (after : ys.Perm (fresh++common))
    (prior : Unique (xs.flatMap (hits g fields))) (next : Unique (ys.flatMap (hits h newFaces)))
    (retain : ∀x∈common,hits g fields x=hits h newFaces x) :
    Registered newFaces h ys (restore reg g fields old h newFaces fresh).ret := by
  have p := before.flatMap_right (hits g fields)
  have q := after.flatMap_right (hits h newFaces)
  rw [List.flatMap_append] at p q
  have same : common.flatMap (hits g fields)=common.flatMap (hits h newFaces) :=
    by rw [List.flatMap_def,List.flatMap_def,List.map_congr_left retain]
  have clear := clear_all ((show Matches reg _ from start).perm p) (prior.perm p)
  rw [same] at clear
  simp only [Registered,restore,TimeM.ret_bind,(read_hits ..).1]
  exact (put_all clear (next.perm q)).perm q.symm

def startLost (g : Store) (fields : Ref → EndRow) (xs : Tape) : TimeM ℕ LostStore := do
  TimeM.tick 2
  let requests ← readHits g fields xs
  writeHits true freshStore requests

theorem initialized (one : Unique (xs.flatMap (hits g fields))) :
    Registered fields g xs (startLost g fields xs).ret ∧
    (startLost g fields xs).time≤88*xs.length+4 := by
  constructor
  · have empty : Matches freshStore [] := fun v => by simp [freshStore]
    simp only [Registered,startLost,TimeM.ret_bind,(read_hits ..).1]
    simpa only [List.append_nil] using put_all (us:=xs.flatMap (hits g fields)) empty (by simpa)
  · have n := hit_count g fields xs
    simp only [startLost,TimeM.time_bind,TimeM.time_tick,(read_hits ..).2,write_cost]
    omega

end Spine
end DCH.Merger.ReversePatch

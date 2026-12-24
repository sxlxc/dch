module

public import DCH.Merger.TieEmit
import Mathlib.Tactic

/-! Inspect the first internal report value to recognize a change of owner. It is the only case where the caller keeps its pivot. In all other cases release the old entry and issue the new public locators. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical

namespace Book

open Cslib.Algorithms.Lean
variable {w : Book} {name refs next : Point → ℕ} {U V : Set Point} {p q : Point}
  {i j : ℕ} {xs : List Point}

def test (get : ℕ → TimeM ℕ Point) (p : Point) : List ℕ → TimeM ℕ (Option ℕ)
  | [] => do
    TimeM.tick 2
    pure none
  | h::_ => do
    let q ← get h
    TimeM.tick 6
    pure (if q=p then some h else none)

def release (get : ℕ → TimeM ℕ Point) (w : Book) (id : ℕ) (p : Point)
    (ids : List ℕ) : TimeM ℕ (Book × List ℕ) := do
  let owner ← test get p ids
  TimeM.tick 8
  match owner with
  | some ref => pure (w.redirect id p ref,[])
  | none => emit get (w.erase id) ids

def scope (I : Inputs) : Set Point := ↑I.visible.toFinset

@[simp] theorem mem_scope {I : Inputs} : p∈scope I ↔ p∈I.visible := List.mem_toFinset

theorem nodup (I : Inputs) : I.visible.Nodup :=
  (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))

theorem report_nodup (I J : Inputs) : (I.report J).Nodup := (nodup J).filter _

variable {I Y : Inputs} {d : Bool} {L : List Point} {get : ℕ → TimeM ℕ Point}
local notation "after_" => I.replace d p L

theorem difference (edit : LegalReplace I d p L) (gone : p∉(after_).points) :
    scope I\{p}∪(↑(I.report after_).toFinset : Set Point)=scope after_ := by
  ext q
  simp only [Set.mem_union,Set.mem_sdiff,mem_scope,Set.mem_singleton_iff,Finset.mem_coe,
    List.mem_toFinset,Inputs.report,List.mem_filter,decide_eq_true_eq]
  have remain : q∈I.visible → q≠p → q∈(after_).visible := fun m n => edit.survivors m n
  have ne : q∈(after_).visible → q≠p :=
    fun m e => by subst q;exact gone (visible_point m)
  tauto

theorem test_absent (p : Point) (gone : p∉xs)
    (payload : ∀q∈xs,(get (next q)).ret=q ∧ (get (next q)).time=6) :
    (test get p (xs.map next)).ret=none ∧ (test get p (xs.map next)).time≤12 := by
  cases xs with
  | nil => exact ⟨rfl,show 2≤12 by decide⟩
  | cons q qs =>
    have ne : q≠p := fun e => gone (e ▸ List.mem_cons_self)
    obtain ⟨value,fee⟩ := payload q List.mem_cons_self
    simp only [test,List.map_cons,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick,
      TimeM.ret_pure,value,fee,ne,↓reduceIte]
    decide

end Book

end DCH.Merger.Tie

module
public import DCH.Unified.Merger.DisjointCoreFront.PatchIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.PatchIndex
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore InitLane DisjointCoreCreate.IndexLane
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr model)
open TieBookWrapper (leftRead rightRead)
variable {b low : Bool} {d : Directory} {s : Mem} {f h g : Heap}
  {w : Word} {vs : List Loc} {xs : List Point} {ads : List ℕ}


def finish := Routine.seq (8 : Fin 35) (rCopy 10 34) (run.bank 19)

structure Result (v t : Wide) (b low : Bool) (xs : List Point) : Prop where
  index : Installed (v.base (R:=16) (K:=19)) (t.base (R:=16) (K:=19)) low b xs
  head : t.reg 34 = v.reg 10
  keep : ∀ i : Fin 19, i.val < 18 → bank t i = bank v i

theorem finish_runs {v : Wide} (a : PatchRows d b low xs f (v.base (R:=16) (K:=19))) :
    ∃ t, finish.Runs v t (9*xs.length+10) (v.size+xs.length) ∧ Result v t b low xs := by
  let y := v.put 34 (v.reg 10)
  have eq : y.base (R:=16) (K:=19) = v.base (R:=16) (K:=19) := by
    apply Store.mk.injEq .. |>.mpr
    constructor
    · funext i
      change y.reg (Fin.castAdd 19 i) = v.reg _
      exact Function.update_of_ne (by simp [Fin.ext_iff];omega) ..
    rfl
  obtain ⟨u,go,bk⟩ := run_ok (s:=y.base (R:=16) (K:=19)) (by rw [eq];exact a :
    PatchRows d b low xs f _)
  have call := run.bank_runs (bank y) go
  unfold bank at call
  rw [Store.extend_base] at call
  let t := u.extend (bank y)
  refine ⟨t,(Routine.seq_runs 8 (rCopy_runs v 10 34) call).mono (by omega)
    (max_le (Nat.le_add_right ..) le_rfl),?_,?_,?_⟩
  · rw [eq] at bk
    rw [show t.base (R:=16) (K:=19) = u from Store.base_extend ..]
    exact bk
  · change (u.extend (bank y)).reg (Fin.natAdd 16 (18 : Fin 19)) = _
    simp only [Store.extend,Fin.addCases_right]
    rfl
  intro i hi
  change (u.extend (bank y)).reg (Fin.natAdd 16 i) = _
  simp only [Store.extend,Fin.addCases_right]
  change y.reg (Fin.natAdd 16 i) = v.reg _
  exact Function.update_of_ne (by simp [Fin.ext_iff];omega) ..

end DCH.Unified.Merger.DisjointCoreFront.PatchIndex

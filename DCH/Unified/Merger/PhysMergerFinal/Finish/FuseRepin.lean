module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseJobs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekLocate
import Mathlib.Tactic

/-! The at most three pin writes following replacement of a run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open CertRefine.PerturbBridge (cmp)
variable {job : Job}

/-- A long eligible run has two clear ends and only its first interior vertex
is enabled. In the shorter cases rewriting an identical pin is harmless. -/
def anchors (us : List Loc) : List Loc := us.take 2 ++ us.getLast?.toList

def claim (job : Job) (v : Loc) : ℕ :=
  if cmp v.point job.west.vertex.point = .lt then job.earlier else job.later

def setPin (job : Job) (v : Loc) (g : Heap) :=
  updField g (some v.cache) 8 (.ptr (claim job v))

def putPins (job : Job) : List Loc → Heap → Heap
  | [],g => g
  | v::vs,g => putPins job vs (setPin job v g)

def repinned (job : Job) (vs : List Loc) (g : Heap) := putPins job (anchors vs) g

@[simp] theorem putPins_keys : (putPins job vs g).keys = g.keys := by
  induction vs generalizing g with
  | nil => rfl
  | cons v vs ih => rw [putPins,ih,setPin,updField_keys]

theorem putPins_mask (a : Compressed x h g) :
    Compressed x (putPins job vs h) (putPins job vs g) := by
  induction vs generalizing h g with
  | nil => exact a
  | cons v vs ih =>
    rw [putPins,putPins]
    exact ih (a.update _ _ _ fun _ _ _ => by decide)

theorem anchors_subset : anchors vs ⊆ vs := by
  intro v mv
  rcases List.mem_append.mp mv with m|m
  · exact List.mem_of_mem_take m
  exact List.mem_of_getLast? (Option.mem_toList.mp m)

theorem read_setPin (rd : h.lookup i = some row) :
    ∃ w, (setPin job v h).lookup i = some w ∧ (∀ j, j ≠ 8 → w j = row j) ∧
      w 8 = if i = v.cache then .ptr (claim job v) else row 8 := by
  by_cases eq : i = v.cache
  · subst i
    exact ⟨_,updField_lookup_self _ _ rd,fun j ne => Function.update_of_ne ne ..,by simp⟩
  exact ⟨_,(updField_lookup_ne _ _ (fun e => eq (Option.some.inj e).symm)).trans rd,
    fun _ _ => rfl,by simp [eq]⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse

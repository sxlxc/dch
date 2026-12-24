module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRinse
import Mathlib.Tactic

/-! Clearing the first hidden vertex clears an entire covered block because the rest have no incoming pin. -/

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


open SpineCore

theorem Allowed.packed (ok : Allowed x h) (mask : Compressed x h g) :
    Allowed x g := by
  intro v mv row rd
  rw [mask.lookup] at rd
  obtain ⟨w,lk,rfl⟩ := Option.map_eq_some_iff.mp rd
  exact (ok v mv _ lk).imp_left fun e => (compress_other (by decide)).trans e

theorem rinse_empty (nil : ∀ v ∈ vs, ∀ row, h.lookup v.cache = some row → row 8 = .nil) :
    rinse h vs = h := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have same : updField h (some v.cache) 8 .nil = h := by
      apply Finmap.ext_lookup
      intro i
      by_cases eq : v.cache = i
      · subst i
        cases rd : h.lookup v.cache with
        | none => simp [updField,rd]
        | some row =>
          rw [updField_lookup_self _ _ rd]
          have zero := nil v List.mem_cons_self _ rd
          rw [←zero,Function.update_eq_self]
      exact updField_lookup_ne _ _ (fun e => eq (Option.some.inj e))
    rw [rinse,same]
    exact ih fun _ m => nil _ (List.mem_cons_of_mem _ m)

theorem disabled (a : State x root h) (pos : x.lane d = pre ++ l::v::tail)
    (one : l.shortcut = some i) (two : v.shortcut = some i) : ¬ Enabled x v := by
  have mv : v ∈ x.lane d := by simp [pos]
  have side : v.side = d := by
    obtain ⟨_,lt,rfl⟩ := List.mem_iff_getElem.mp mv
    exact ((a.lanes d).cells _ lt).1
  rintro (none|⟨u,pair,diff⟩)
  · cases none.symm.trans two
  rw [side] at pair
  have same := unique_before (a.lanes d).unique.of_map
    (a:=pre++[l]) (b:=tail) (by simp [pos]) pair
  have eq : l = u := Option.some.inj (by simpa using same)
  exact diff (eq ▸ one.trans two.symm)

theorem rinse_block (a : State x root h) (ok : Allowed x g)
    (pos : x.lane d = pre ++ v::(vs ++ tail))
    (marks : ∀ z ∈ v::vs, z.shortcut = some i) :
    rinse g (v::vs) = updField g (some v.cache) 8 .nil := by
  have ok' : Allowed x (updField g (some v.cache) 8 .nil) :=
    ok.rinse (vs:=[v])
  rw [rinse]
  apply rinse_empty
  intro u mu row rd
  obtain ⟨left,right,cut⟩ := List.append_of_mem mu
  have mv : u ∈ x.lane d := by simp [pos,mu]
  apply (ok' _ (mem_all mv) row rd).resolve_right
  have ne : v::left ≠ [] := by simp
  obtain ⟨l,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  let z := (v::left).getLast ne
  have mz : z ∈ v::vs := by
    have sub : v::left ⊆ v::vs := List.cons_subset_cons _ (by rw [cut]; exact List.subset_append_left ..)
    exact sub (List.getLast_mem ne)
  have lane : x.lane d = (pre++l) ++ z::u::(right++tail) := by
    calc
      _ = pre ++ (v::left) ++ u::(right++tail) := by simp [pos,cut]
      _ = _ := by rw [eq]; simp [z]
  exact disabled a lane (marks _ mz) (marks _ (List.mem_cons_of_mem _ mu))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse

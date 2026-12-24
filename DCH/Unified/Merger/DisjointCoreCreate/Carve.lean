module
public import DCH.Unified.Merger.DisjointCoreCreate.Inventory
public import DCH.Unified.Merger.DisjointCoreCreate.BackLinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split leftRead rightRead)
open SymbolicCreate (HeapSub)
variable {h k f : Heap} {xs ys : List Loc} {ns : List ℕ}

theorem Inventory.read (a : Inventory h ns) (sub : HeapSub h k) {i : ℕ} (m : i ∈ ns)
    {r : Row} (lk : k.lookup i = some r) : h.lookup i = some r := by
  obtain ⟨q,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.keys.symm ▸ List.mem_toFinset.mpr m))
  exact rd.trans ((sub i q rd).symm.trans lk)

theorem wire_sub (j : Fin 10) (vs : List Loc) (sub : HeapSub h k) :
    HeapSub (wire j h vs) (wire j k vs) := by
  induction vs with
  | nil => exact sub
  | cons v vs ih =>
    intro i r lk
    rw [wire] at lk ⊢
    by_cases e : i = v.addr
    · subst i
      obtain ⟨u,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (by
        have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
        rw [updField_keys] at m
        exact m))
      exact (updField_lookup_self _ _ (ih _ _ rd)).trans
        ((updField_lookup_self _ _ rd).symm.trans lk)
    rw [updField_lookup_ne _ _ (by simpa using Ne.symm e)] at lk ⊢
    exact ih _ _ lk


theorem after_sub (out : List Loc) (sub : HeapSub h k) :
    HeapSub (doubly h out) (doubly k out) := wire_sub _ _ (wire_sub _ _ sub)

@[simp] theorem after_keys (out : List Loc) (h : Heap) : (doubly h out).keys = h.keys := by
  simp [doubly]

theorem after_split (out : List Loc) (a : Split k h f) :
    Split (doubly k out) (doubly h out) (doubly f out) := by
  have l := after_sub out (h:=h) (k:=k) (fun _ _ => a.read)
  have r := after_sub out (h:=f) (k:=k) (by
    intro i v lk;rw [a.eq];exact rightRead a.sep lk)
  refine ⟨?_,by rw [rows_disjoint_iff_keys,after_keys,after_keys,← rows_disjoint_iff_keys];exact a.sep⟩
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ doubly h out
  · obtain ⟨u,rd⟩ := Finmap.mem_iff.mp m
    exact (l _ _ rd).trans (leftRead rd).symm
  rw [Finmap.lookup_union_right m]
  by_cases n : i ∈ doubly f out
  · obtain ⟨u,rd⟩ := Finmap.mem_iff.mp n
    exact (r _ _ rd).trans rd.symm
  rw [Finmap.lookup_eq_none.mpr n,Finmap.lookup_eq_none,← Finmap.mem_keys,after_keys,
    a.eq,Finmap.keys_union,Finset.mem_union]
  simp only [← Finmap.mem_keys,after_keys] at m n
  exact not_or.mpr ⟨m,n⟩

end DCH.Unified.Merger.DisjointCoreCreate

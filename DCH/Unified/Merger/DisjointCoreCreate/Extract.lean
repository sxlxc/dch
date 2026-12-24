module
public import DCH.Unified.Merger.DisjointCoreCreate.Carve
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

open TieBookWrapper (Split emptySep rightRead)
open SymbolicCreate (HeapSub)
variable {h k f : Heap} {ns ms : List ℕ}

theorem Inventory.from_keys (e : h.keys = ns.toFinset) (nd : ns.Nodup) : Inventory h ns :=
  ⟨e,by rw [e,List.toFinset_card_of_nodup nd]⟩

theorem Inventory.reorder (a : Inventory h ns) (perm : ns.Perm ms) : Inventory h ms := by
  refine ⟨?_,a.count.trans perm.length_eq⟩
  rw [a.keys];ext i;simpa using perm.mem_iff (a:=i)

theorem Inventory.split (a : Inventory h (ns++ms)) :
    ∃ g k, Split h g k ∧ Inventory g ns ∧ Inventory k ms := by
  induction ns generalizing h with
  | nil => exact ⟨∅,h,⟨Finmap.empty_union.symm,emptySep _⟩,⟨by simp,by simp⟩,a⟩
  | cons i ns ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp a.simple
    have eq : h.keys = insert i (ns++ms).toFinset := by rw [a.keys];simp
    have fr : i ∉ (ns++ms).toFinset := List.mem_toFinset.not.mpr fresh
    have rest : Inventory (h.erase i) (ns++ms) :=
      .from_keys (by rw [Finmap.keys_erase,eq,Finset.erase_insert fr]) nd
    obtain ⟨g,k,part,l,r⟩ := ih rest
    obtain ⟨v,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (show i ∈ h.keys by rw [eq];simp))
    have back : (h.erase i).insert i v = h := by
      apply Finmap.ext_lookup
      intro j
      by_cases e : j = i
      · subst j;rw [Finmap.lookup_insert,lk]
      rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne e]
    have q := part.insert (i:=i) (by simp [← Finmap.mem_keys,r.keys,
      (not_or.mp (mt List.mem_append.mpr fresh)).2]) v
    rw [back] at q
    exact ⟨_,_,q,.from_keys (by rw [keys_insert_eq,l.keys,List.toFinset_cons])
      ((List.sublist_append_left (i::ns) ms).nodup a.simple),r⟩

theorem split_left {g : Heap} (sub : HeapSub h f) (p : Split h k g) : HeapSub k f :=
  fun _ _ e => sub _ _ (p.read e)
theorem split_right {g : Heap} (sub : HeapSub h f) (p : Split h k g) : HeapSub g f := by
  intro i r e
  apply sub
  rw [p.eq];exact rightRead p.sep e

end DCH.Unified.Merger.DisjointCoreCreate

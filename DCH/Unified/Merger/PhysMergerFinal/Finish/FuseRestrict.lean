module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRebase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

namespace Restrict
variable {f q zone : Heap} {p s : Option ℕ} {word : Word}
  {left right : List Cut} {extraHeap : Heap} {D : ℕ → Prop}

def part (f h : Heap) : Heap := f.keys.toList.foldr (fun i g => g.erase i) h

theorem at_key : (part f h).lookup i = if i ∈ f then none else h.lookup i := by
  have go (xs : List ℕ) :
      (xs.foldr (fun j (g : Heap) => g.erase j) h).lookup i =
        if i ∈ xs then none else h.lookup i := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases e : i = a
      · subst a;simp
      rw [List.foldr_cons,Finmap.lookup_erase_ne e,ih]
      simp [e]
  simpa only [part,Finset.mem_toList,Finmap.mem_keys] using go f.keys.toList

theorem read (off : i ∉ f) : (part f h).lookup i = h.lookup i := by
  rw [at_key,ite_eq_right off]

theorem missing (m : i ∈ f) : i ∉ part f h :=
  Finmap.lookup_eq_none.mp (by rw [at_key,ite_eq_left m])

theorem eq (sp : Split h g f) : part f h = g := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · rw [at_key,ite_eq_left m,Finmap.lookup_eq_none.mpr (fun n => sp.sep i n m)]
  rw [read m,sp.eq,Finmap.lookup_union_left_of_not_in m]

theorem unframe (kept : ∀ i r, f.lookup i = some r → h.lookup i = some r) :
    Split h (part f h) f := by
  refine ⟨?_,fun _ n m => missing m n⟩
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · obtain ⟨r,rd⟩ := Finmap.mem_iff.mp m
    rw [Finmap.lookup_union_right (missing m),kept _ _ rd,rd]
  rw [Finmap.lookup_union_left_of_not_in m,read m]

theorem erase : part f (h.erase i) = (part f h).erase i := by
  apply Finmap.ext_lookup
  intro k
  by_cases e : k = i
  · subst k;simp [at_key]
  rw [Finmap.lookup_erase_ne e,at_key,Finmap.lookup_erase_ne e,at_key]

theorem field : part f (updField h p j word) = updField (part f h) p j word := by
  apply Finmap.ext_lookup
  intro k
  by_cases e : p = some k
  · rw [e,at_key]
    by_cases mem : k ∈ f
    · simp [updField,at_key,mem]
    rw [ite_eq_right mem]
    cases lk : h.lookup k <;> simp [updField,read mem,lk]
  rw [updField_lookup_ne _ _ e,at_key,updField_lookup_ne _ _ e,at_key]

theorem discardCut : part f (CutList.drop h root d left c right) =
    CutList.drop (part f h) root d left c right := by
  unfold CutList.drop unlinkedCut erasedHead
  rw [erase,erase,erase,field]
  cases (left.map Cut.addr).getLast? <;> rw [bypassCut,field] <;> rfl

theorem remove (m : Removed root d h cs gone left g) :
    Removed root d (part f h) cs gone left (part f g) := by
  induction m with
  | init => exact .init
  | drop _ ih => rw [discardCut];exact .drop ih

theorem packed (m : Packed D h g) : Packed D (part f h) (part f g) := by
  constructor
  intro i
  rw [at_key,at_key,m.lookup]
  split <;> rfl

end Restrict
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish

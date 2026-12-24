module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRestrict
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

theorem wash : part f (rinse h us) = rinse (part f h) us := by
  induction us generalizing h with
  | nil => rfl
  | cons _ _ ih => rw [rinse,rinse,ih,field]

theorem clean : part f (cleaned h us) = cleaned (part f h) us := by
  induction us generalizing h with
  | nil => rfl
  | cons _ _ ih => rw [cleaned,cleaned,ih,field]

theorem pin : part f (putPins job us h) = putPins job us (part f h) := by
  induction us generalizing h with
  | nil => rfl
  | cons _ _ ih => rw [putPins,putPins,ih,setPin,setPin,field]

theorem mark : part f (label h i us) = label (part f h) i us := by
  induction us generalizing h with
  | nil => rfl
  | cons _ _ ih => rw [label,label,ih,field]

theorem restrict_output (o : Chord.Output h g root d l r vs p c)
    (safe : ∀ i ∈ c.ids, i ∉ f) :
    Chord.Output (part f h) (part f g) root d l r vs p c := by
  obtain ⟨a,sp,block⟩ := o.split
  have order : part f (Chord.placed h root d vs p c.addr) =
      Chord.placed (part f h) root d vs p c.addr := by
    rw [Chord.placed,Chord.placed,field,field,mark]
  refine ⟨a,?_,block⟩
  rw [←order]
  constructor
  · apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ f
    · have no : i ∉ a := by
        intro n
        rw [←Finmap.mem_keys,block.inv.keys,List.mem_toFinset] at n
        exact safe _ n m
      rw [Finmap.lookup_union_right (missing m),Finmap.lookup_eq_none.mpr no,
        Finmap.lookup_eq_none.mpr (missing m)]
    rw [read m,sp.eq]
    by_cases n : i ∈ Chord.placed h root d vs p c.addr
    · have off : i ∉ a := sp.sep i n
      rw [Finmap.lookup_union_left n,Finmap.lookup_union_left_of_not_in off,read m]
    rw [Finmap.lookup_union_right n,Finmap.lookup_union_right
      (Finmap.lookup_eq_none.mp ((read m).trans (Finmap.lookup_eq_none.mpr n)))]
  intro i n ma
  have mem : i ∈ c.ids := by
    rwa [←List.mem_toFinset,←block.inv.keys,Finmap.mem_keys]
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp n
  rw [read (safe _ mem)] at rd
  exact sp.sep i (Finmap.mem_of_lookup_eq_some rd) ma

end Restrict
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish

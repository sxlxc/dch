module

public import DCH.Unified.Merger.MergerReplace.Survivors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

/-- Two source occurrences. Both incoming slots can reside in the same
core directory, in which case their fields differ. -/
structure Twin (a b : Cut) (h : Rows 10) : Prop where
  edited : a.Stored h
  other : b.Stored h
  distinct : a.victim ≠ b.victim
  left : a.parent ≠ b.victim
  right : b.parent ≠ a.victim
  cache : b.victim ≠ a.cache
  slot : a.parent = b.parent → a.field ≠ b.field

/-- Keep the public address and its visibility link, but install the
opposite source's successor, tagged coordinate cache and predecessor. -/
def survivor (a b : Cut) : Row :=
  Function.update (Function.update (Function.update a.old 1 (b.old 1))
    2 (b.old 2)) 6 (b.old 6)

def retiring (a b : Cut) : Row :=
  Function.update (Function.update b.old 1 (a.old 1)) 2 (a.old 2)

def otherParent (a b : Cut) : Row := Function.update b.before b.field (.ptr a.victim)

def editedParent (a b : Cut) : Row :=
  if a.parent = b.parent then otherParent a b else a.before

def crossed (a b : Cut) (h : Rows 10) :=
  (((h.insert a.victim (survivor a b)).insert b.victim (retiring a b)).insert
    b.parent (otherParent a b)).insert a.parent
      (Function.update (editedParent a b) a.field (.ptr b.victim))

def exchanged (a b : Cut) : Cut :=
  ⟨a.parent,a.field,b.victim,a.cache,
    Function.update (editedParent a b) a.field (.ptr b.victim),retiring a b⟩

namespace Twin
variable (z : Twin a b h)
include z

theorem keys : (crossed a b h).keys = h.keys := by
  have ma : a.victim ∈ h.keys := Finmap.mem_of_lookup_eq_some z.edited.victim
  have mb : b.victim ∈ h.keys := Finmap.mem_of_lookup_eq_some z.other.victim
  have pa : a.parent ∈ h.keys := Finmap.mem_of_lookup_eq_some z.edited.parent
  have pb : b.parent ∈ h.keys := Finmap.mem_of_lookup_eq_some z.other.parent
  simp only [crossed,keys_insert_eq,Finset.insert_eq_of_mem ma,Finset.insert_eq_of_mem mb,
    Finset.insert_eq_of_mem pa,Finset.insert_eq_of_mem pb]

theorem stored : (exchanged a b).Stored (crossed a b h) := by
  refine ⟨Finmap.lookup_insert _,?_,by simp [exchanged],?_,?_,z.cache,z.left,z.edited.right⟩
  · simp [exchanged,crossed,z.left.symm,z.other.left.symm]
  · simp [exchanged,retiring,z.edited.data]
  change a.cache ∈ crossed a b h
  rw [← Finmap.mem_keys,z.keys]
  exact Finmap.mem_keys.mpr z.edited.live

theorem public_row : (crossed a b h).lookup a.victim = some (survivor a b) := by
  simp [crossed,z.edited.left.symm,z.right.symm,z.distinct]

theorem incoming (xs : List Cell) (away : b.parent ≠ a.cache) :
    ∃ r, ((exchanged a b).after (crossed a b h) xs).lookup b.parent = some r ∧
      r b.field = .ptr a.victim := by
  by_cases e : a.parent = b.parent
  · rw [Cut.after,show (exchanged a b).parent = b.parent from e]
    refine ⟨_,Finmap.lookup_insert _,?_⟩
    simp [exchanged,editedParent,e,otherParent,(z.slot e).symm]
  refine ⟨otherParent a b,?_,by simp [otherParent]⟩
  simp [Cut.after,exchanged,crossed,Ne.symm e,z.other.left,away,Finmap.lookup_erase_ne]

end Twin
end DCH.Unified.Merger.MergerReplaceCycle.Shared

module

public import DCH.Incremental.NativeCredit
public import DCH.Machine.Protected
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! The native upper chain reaches only its tree nodes and catalog
records. Every other address in a shared heap can be protected during
an insertion, including old inputs waiting for a rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Protection Columns.TreeMachine RBTree RBNode
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def active (t : NativeTree) (ids : Finset ℕ) := names t ∪ ids
def protectedRows (h : Heap 4) (t : NativeTree) (ids : Finset ℕ) := h.keys\active t ids

theorem root_safe {D : Finset ℕ} {t : NativeTree} (outside : ∀i∈names t,i∉D) : Avoid D (root t) := by
  cases t with
  | nil => exact nil_avoids _
  | node c l v r => exact (ptr_avoids ..).mpr (outside _ (Finset.mem_insert_self ..))

theorem Links.safe {D ids read w opt} (link : Links ids read w opt) (apart : ∀i∈ids,i∉D) : Avoid D w := by
  cases opt with
  | none => exact link ▸ nil_avoids _
  | some q =>
    obtain ⟨⟨i,hi,rfl⟩,_⟩ := link
    exact (ptr_avoids ..).mpr (apart _ hi)

theorem Catalog.safe {D h ids read} (cat : Catalog h ids read) (apart : ∀i∈ids,i∉D)
    {i row} (mem : i∈ids) (rd : h.lookup i=some row) : Values D row := by
  obtain ⟨l,r,eq,ll,rr⟩ := cat i mem
  cases Option.some.inj (rd.symm.trans eq)
  intro f;fin_cases f
  · exact scalar_avoids _ _
  · exact scalar_avoids _ _
  · exact ll.safe apart
  · exact rr.safe apart

theorem tree_safe {D ids : Finset ℕ} {h : Heap 4} {t : NativeTree} (stored : Stored h t) (refs : References ids t)
    (away : ∀i∈names t,i∉D) (payloads : ∀i∈ids,i∉D) {i row} (mem : i∈names t) (rd : h.lookup i=some row) :
    Values D row := by
  induction stored with
  | nil => cases Finset.notMem_empty _ mem
  | @node c l v r hit _ _ il ir =>
    have left_ (j) (hj : j∈names l) := away j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    have right_ (j) (hj : j∈names r) := away j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
    rcases Finset.mem_insert.mp mem with rfl | in_
    · cases Option.some.inj (rd.symm.trans hit)
      obtain ⟨p,hp,ptr⟩ := refs.1
      intro f;fin_cases f
      · cases c with | red => exact scalar_avoids _ _ | black => exact nil_avoids _
      · change Avoid D v.data;rw [ptr];exact (ptr_avoids ..).mpr (payloads _ hp)
      · exact root_safe left_
      · exact root_safe right_
    · rcases Finset.mem_union.mp in_ with lmem | rmem
      · exact il refs.2.1 left_ lmem
      · exact ir refs.2.2 right_ rmem

theorem Chain.guard {h ids read t} (chain : Chain h ids read t) (regs : Fin R→Word)
    (safe : Values (protectedRows h t ids) regs) : Guard (protectedRows h t ids) ⟨regs,h⟩ := by
  let D := protectedRows h t ids
  have away (i) (hi : i∈names t) : i∉D := fun hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_left _ hi)
  have rest (i) (hi : i∈ids) : i∉D := fun hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_right _ hi)
  refine ⟨Finset.sdiff_subset,safe,?_⟩
  intro i row miss rd
  have inside : i∈active t ids := by
    by_contra outside
    exact miss (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,outside⟩)
  rcases Finset.mem_union.mp inside with tree | data
  · exact tree_safe chain.index.stored chain.index.references away rest tree rd
  · exact chain.catalog.safe rest data rd

end DCH.Incremental.NeighborPayload

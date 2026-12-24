module

public import DCH.Hull.ChartLineOrigins
import Mathlib.Tactic

/-! The owner cell either belongs to the old ticket or lies outside every old allocation. In both cases old cells remain readable. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}

open Outer.Catalog (TicketBook)
variable {B : TicketBook}
open BucketMemory.Native.Historical (Preserves)
variable {book book' w : Rows 6} {g f : Point → ℕ} {q : Point}

theorem Change.preserve (add : Change c b h k db a i p) (keep : Preserves book h)
    (off : a∉book) : Preserves book k := by
  intro l u rd
  have read := keep _ _ rd
  have ne : l≠a := fun eq => off (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  exact (add.same _ (Finmap.mem_of_lookup_eq_some read) ne).trans read

theorem Change.origin (add : Change c b h k db a ((B.intern p).ret.tag p) p)
    (rep : Stored c h db B) (old : Cells c B h book g)
    (desc : k.lookup (name b (B.intern p).ret p)=some v) (handle : v 3=.ptr r) :
    (p∈B.domain ∧ r=g p) ∨ r∉h.keys := by
  rcases add.result with ⟨rfl,rfl⟩|⟨d,rfl,_,w,rd,slot⟩
  · have mem : p∈B.domain := not_not.mp fun no =>
      (rep.bound _ add.after.active).ne ((lookup B p).1.mpr no).symm
    obtain ⟨w,read,data,_⟩ := (old.all_ p mem).forward
    rw [name,(B.intern_ok p).1.tag p mem] at desc
    cases Option.some.inj (desc.symm.trans read)
    exact .inl ⟨mem,Word.ptr.inj (handle.symm.trans data)⟩
  · cases Option.some.inj (desc.symm.trans rd)
    obtain rfl := Word.ptr.inj (handle.symm.trans slot)
    exact .inr (fresh_free h)

theorem grow_book (read : k.lookup r=some v) (keep : Preserves book k) :
    Preserves (book.insert r v) k ∧ Preserves book (book.insert r v) := by
  constructor
  · intro l u rd
    by_cases eq : l=r
    · subst l;rw [Finmap.lookup_insert] at rd;exact read.trans rd
    · rw [Finmap.lookup_insert_of_ne _ eq] at rd;exact keep _ _ rd
  · intro l u rd
    by_cases eq : l=r
    · subst l;rw [Finmap.lookup_insert];exact read.symm.trans (keep _ _ rd)
    · rw [Finmap.lookup_insert_of_ne _ eq,rd]

end DCH.Primal.Physical.ChartIndex.Buckets.Lines

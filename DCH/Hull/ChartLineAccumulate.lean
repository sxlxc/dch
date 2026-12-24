module

public import DCH.Hull.ChartLineTransfer
import Mathlib.Tactic

/-! Extend the owner table at a new address or reuse the old one. Every previous ticket retains its owner cell. -/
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

structure Extension (h book book' : Rows 6) : Prop where
  preserve : Preserves book book'
  new_ : ∀l∈book',l∈h.keys → l∈book

theorem Change.accumulate (add : Change c b h k db a ((B.intern p).ret.tag p) p)
    (rep : Stored c h db B) (old : Cells c B h book g)
    (away : a∉storage c.registry) (off : a∉book) :
    ∃book' f,Cells b (B.intern p).ret k book' f ∧
      Extension h book book' ∧ ∀q∈B.domain,f q=g q := by
  let T := (B.intern p).ret
  obtain ⟨active,v,r,u,z,_,_,owner,link,free,rd,at_,coords⟩ := add.after
  have split_ := add.origin rep old rd at_
  have kept := add.preserve old.kept off
  obtain ⟨store,grow⟩ := grow_book owner kept
  let f := Function.update g p r
  have same (q) (hq : q∈B.domain) : f q=g q := by
    by_cases e : q=p
    · subst q
      have old_ := old.all_ p hq
      obtain ⟨w,read,handle,_⟩ := old_.forward
      have ne : name c B p≠a :=
        fun eq => away (eq ▸ (show name c B p∈storage c.registry from loc_mem _ old_.active none))
      have stable := (add.same _ (Finmap.mem_of_lookup_eq_some read) ne).trans read
      rw [(B.intern_ok p).1.tag p hq,(add.old _ old_.active).2] at rd
      cases Option.some.inj (stable.symm.trans rd)
      exact (Function.update_self ..).trans (Word.ptr.inj (at_.symm.trans handle))
    · exact Function.update_of_ne e ..
  refine ⟨book.insert r u,f,⟨store,?_,?_⟩,⟨grow,?_⟩,same⟩
  · intro l hl
    rcases Finmap.mem_insert.mp hl with rfl|mem
    · exact free
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact add.apart _ (Finmap.mem_of_lookup_eq_some (old.kept _ _ hit)) (old.apart _ mem)
  · intro q hq
    rw [(lookup B p).2.2] at hq
    rcases Set.mem_insert_iff.mp hq with rfl|mem
    · have eq : f q=r := Function.update_self ..
      refine ⟨active,⟨z,rd,by rw [eq];exact at_,coords⟩,u,?_,link⟩
      rw [eq];exact Finmap.lookup_insert _
    obtain ⟨valid,⟨w,read,handle,xy⟩,u',hit,link'⟩ := old.all_ q mem
    obtain ⟨on_,keep⟩ := add.old _ valid
    have ne : name c B q≠a :=
      fun eq => away (eq ▸ (show name c B q∈storage c.registry from loc_mem _ valid none))
    have stable := (add.same _ (Finmap.mem_of_lookup_eq_some read) ne).trans read
    have addr : name b T q=name c B q := by
      unfold name T
      rw [(B.intern_ok p).1.tag q mem,keep]
    refine ⟨?_,⟨w,addr.symm ▸ stable,by rw [same _ mem];exact handle,xy⟩,u',?_,?_⟩
    · rw [(B.intern_ok p).1.tag q mem];exact on_
    · rw [same _ mem];exact grow _ _ hit
    · rw [show name b (B.intern p).ret q=_ from addr];exact link'
  · intro l hl prior
    rcases Finmap.mem_insert.mp hl with rfl|mem
    · obtain ⟨hq,eq⟩ := split_.resolve_right (not_not.mpr prior)
      rw [eq];exact (old.all_ p hq).live
    · exact mem

end DCH.Primal.Physical.ChartIndex.Buckets.Lines

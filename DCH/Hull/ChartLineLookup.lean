module

public import DCH.Hull.ChartLineContacts
import Mathlib.Tactic

/-! The directory uniqueness proof identifies a returning ticket. This makes both reads of its saved owner pointer safe. -/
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
open Outer.Catalog
open Growth.Epoch.Registry (Uptake)
variable {D E : TicketTree.Directory} {xs ys : List ℕ}


theorem Contacts.connection (old : Contacts B h g D) (cells : Cells c B h book g)
    (one : TicketTree.Unique D T) (mem : a∈D.ids) (coord : D.coord a=p) (prior : p∈B.domain) :
    Connection c h a (B.tag p) p := by
  obtain ⟨i,live,key,v,rd,ptr⟩ := old _ prior
  have eq := one.unique i live a mem (key.trans coord.symm)
  subst i
  have here := cells.all_ p prior
  obtain ⟨z,read,desc,xx,yy⟩ := here.forward
  obtain ⟨u,owner,rev⟩ := here.reverse
  exact ⟨here.active,v,g p,u,z,rd,ptr,cells.kept _ _ owner,rev,
    cells.apart _ here.live,read,desc,xx,yy⟩

theorem Contacts.insert (old : Contacts B h g D)
    (add : Change c b h k db a ((B.intern p).ret.tag p) p) (mem : a∈D.ids)
    (coord : D.coord a=p) (cells : Cells b (B.intern p).ret k book f)
    (same : ∀q∈B.domain,f q=g q) :
    Contacts (B.intern p).ret k f D := by
  intro q hq
  have post := cells.all_ q hq
  rw [(lookup B p).2.2] at hq
  by_cases ep : q=p
  · subst q
    obtain ⟨_,v,r,u,w,rd,ptr,_,_,_,found,back,_⟩ := add.after
    obtain ⟨z,read,word,_⟩ := post.forward
    cases Option.some.inj (read.symm.trans found)
    have rfl' := Word.ptr.inj (back.symm.trans word)
    exact ⟨a,mem,coord,v,rd,ptr.trans (congrArg _ rfl')⟩
  · have oldq := (Set.mem_insert_iff.mp hq).resolve_left ep
    obtain ⟨i,live,key,v,rd,ptr⟩ := old q oldq
    have ne : i≠a := by rintro rfl;exact ep (key.symm.trans coord)
    exact ⟨i,live,key,v,(add.same _ (Finmap.mem_of_lookup_eq_some rd) ne).trans rd,
      ptr.trans (congrArg _ (same _ oldq).symm)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines

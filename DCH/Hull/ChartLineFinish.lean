module

public import DCH.Hull.ChartLineRestore
public import DCH.Hull.ChartLineLookup
import Mathlib.Tactic

/-! Keep the ticket links and separation invariant across a promotion and an external heap split. -/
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


variable {next_ z owned : Rows 6} {l : ℕ}

theorem Contacts.transfer (old : Contacts B h g D) (read : ∀l∈D.ids,k.lookup l=h.lookup l) :
    Contacts B k g D := by
  intro q hq
  obtain ⟨i,hit,key,v,rd,back⟩ := old q hq
  exact ⟨i,hit,key,v,(read i hit).trans rd,back⟩

theorem Restored.separate (part : Restored c h k frame w book D xs)
    (old : Stored c h db B) (cells : Cells c B h book g) (rank : Preserves w h) :
    Outside c h w book D xs := by
  constructor
  intro i mem
  refine ⟨?_,fun hi => part.away i (.inl hi) mem,fun hi => part.away i (.inr hi) mem⟩
  rcases mem with h|h|h
  · exact included rank h
  · exact included cells.kept h
  · exact BucketMemory.Native.storage_live old.registry h

structure Intact (h k : Rows 6) (D : TicketTree.Directory) (xs : List ℕ) : Prop where
  tickets : ∀l∈D.area,(Arena.project k).lookup l=(Arena.project h).lookup l
  roster : ∀l∈xs,k.lookup l=h.lookup l

theorem Outside.complete (safe : Outside c owned w book D xs)
    (eq : h=owned ∪ frame) (dis : owned.Disjoint frame)
    (area : ∀l,l∈D.area ∨ l∈xs → l∈owned) (hit : a∈D.ids) (away : a∉xs) (coord : D.coord a=p)
    (contacts : Contacts B h g D) (same : ∀q∈B.domain,f q=g q)
    (add : Change c b h m db a ((B.intern p).ret.tag p) p)
    (more : Extension h book book') (cells : Cells b (B.intern p).ret m book' f)
    {inner_ : Rows 6} (old : m=w ∪ (book' ∪ inner_))
    (post : k=z ∪ (next_ ∪ inner_)) (apart : z.Disjoint (next_ ∪ inner_))
    (ind : next_.Disjoint inner_) :
    ∃after,Restored b after k frame z next_ D xs ∧ Contacts (B.intern p).ret after f D ∧
      Intact owned after D xs := by
  have ticket (l) (hl : l∈D.ids) : l∈D.area ∨ l∈xs := .inl (Finset.mem_union_left _ hl)
  obtain ⟨ret,read⟩ := return_heap add more old post apart ind (safe.away (ticket _ hit)).1
  obtain ⟨after,split_⟩ := ret.restore safe eq dis area hit add.apart
  have old_ (l) (mem : l∈D.area ∨ l∈xs) : l∈h.keys := by
    rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ (area l mem)
  have prior (l) (mem : l∈D.area ∨ l∈xs) : h.lookup l=owned.lookup l := by
    rw [eq,Finmap.lookup_union_left (area l mem)]
  have same_ (l) (mem : l∈D.area ∨ l∈xs) (ne : l≠a) : after.lookup l=owned.lookup l := by
    have kept := ret.rows _ (old_ _ mem) (safe.away mem).1 ne
    rw [split_.split,Finmap.union_comm_of_disjoint split_.apart,
      Finmap.lookup_union_right (dis _ (area l mem))] at kept
    exact kept.trans (prior _ mem)
  refine ⟨after,split_,(contacts.insert add hit coord cells same).transfer ?_,?_,
    fun l hl => same_ l (.inr hl) (fun e => away (e ▸ hl))⟩
  · intro l hl
    exact (split_.tickets _ hl).trans (read _ (old_ _ (ticket _ hl)) (safe.away (ticket _ hl)).1)
  intro l hl
  rw [Arena.project_lookup,Arena.project_lookup]
  by_cases e : l=a
  · subst l
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (area a (ticket _ hit))
    obtain ⟨u,rd',same⟩ := ret.ticket v ((prior a (ticket _ hit)).trans rd)
    rw [split_.tickets a hit,rd',rd,Option.map_some,Option.map_some]
    congr 1
    funext i
    exact same (Fin.castAdd 2 i) (by intro e; have := congrArg Fin.val e; simp at this; omega)
  · rw [same_ _ (.inl hl) e]

end DCH.Primal.Physical.ChartIndex.Buckets.Lines

module

public import DCH.Incremental.RangeEraseMachine
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! A resident catalog of payloads for an insertion-only base. Old
payloads may still supply neighbor coordinates after their tree entry
has been replaced. Every adjacency handle either denotes a catalog
point or is nil. Tree edits therefore preserve all adjacency reads. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine RBTree RBNode Columns.TreeMachine
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical
abbrev Nbr := Merger.Neighbors

def Links (ids : Finset ℕ) (read : Word → Nbr) (w : Word) : Option Point → Prop
  | none => w=.nil
  | some q => (∃ i∈ids,w=.ptr i) ∧ (read w).point=q

def Catalog (h : Heap 4) (ids : Finset ℕ) (read : Word → Nbr) :=
  ∀ i∈ids, let v := read (.ptr i)
    ∃ l r,h.lookup i=some (row (.scalar v.point.1) (.scalar v.point.2) l r) ∧ Links ids read l v.prev ∧ Links ids read r v.next

theorem Catalog.table {h ids read} (cat : Catalog h ids read) : Table h ids (key ∘ read) := by
  intro i mem
  obtain ⟨l,r,rd,_,_⟩ := cat i mem
  exact ⟨_,rd,rfl⟩

theorem Catalog.live {h ids read} (cat : Catalog h ids read) : ids⊆h.keys :=
  fun i hi => by obtain ⟨_,_,rd,_,_⟩ := cat i hi;exact Finmap.mem_of_lookup_eq_some rd

theorem Catalog.coords {h ids read} (cat : Catalog h ids read) {w o} (link : Links ids read w o) : AtOption h w o := by
  cases o with
  | none => exact link
  | some q =>
    obtain ⟨⟨a,mem,rfl⟩,rfl⟩ := link
    obtain ⟨_,_,rd,_,_⟩ := cat a mem
    exact ⟨a,_,rfl,rd,rfl,rfl⟩

theorem Catalog.resident {h ids read} (cat : Catalog h ids read) {w} (mem : ∃ i∈ids,w=.ptr i) : Resident h w (read w) := by
  obtain ⟨i,inside,rfl⟩ := mem
  obtain ⟨l,r,rd,lo,hi⟩ := cat i inside
  exact ⟨i,l,r,rfl,rd,cat.coords lo,cat.coords hi⟩

theorem Catalog.mono {h k ids read} (cat : Catalog h ids read)
    (frame : ∀ i∈ids,k.lookup i=h.lookup i) : Catalog k ids read := by
  intro i hi
  obtain ⟨l,r,rd,lo,up⟩ := cat i hi
  exact ⟨l,r,(frame i hi).trans rd,lo,up⟩

theorem Links.extend {ids read w v} (link : Links ids read w v) (a : ℕ) (value : Nbr) (new_ : a∉ids) :
    Links (insert a ids) (Function.update read (.ptr a) value) w v := by
  cases v with
  | none => exact link
  | some q =>
    obtain ⟨⟨i,hi,rfl⟩,rd⟩ := link
    exact ⟨⟨i,Finset.mem_insert_of_mem hi,rfl⟩,(congrArg Merger.Neighbors.point (Function.update_of_ne
      (show (Word.ptr i)≠.ptr a by simpa using (fun e => new_ (e ▸ hi) : i≠a)) ..)).trans rd⟩

structure Chain (h : Heap 4) (ids : Finset ℕ) (read : Word → Nbr) (t : Columns.TreeMachine.Tree) : Prop where
  index : Index (key ∘ read) ids h t
  catalog : Catalog h ids read

theorem Chain.queries {h ids read t S} (c : Chain h ids read t) (rep : Incremental.Rep (contents read t) S) :
    MutableQueries.Rep read t h S := ⟨c.index.stored,rep,All_def.mpr (fun v hv => c.catalog.resident (All_def.mp c.index.references v hv))⟩

theorem Chain.empty (h : Heap 4) (read : Word → Nbr) : Chain h ∅ read .nil :=
  ⟨⟨.nil,trivial,by simp [Table],trivial,by simp⟩,by simp [Catalog]⟩

def handlesRead (ids : Finset ℕ) (f g : Word → Nbr) := ∀ i∈ids,f (.ptr i)=g (.ptr i)

theorem contents_eq {ids f g} (agree : handlesRead ids f g) {t : Columns.TreeMachine.Tree}
    (refs : References ids t) : contents f t=contents g t := by
  induction t with
  | nil => rfl
  | node c l v r il ir =>
    obtain ⟨⟨i,hi,ptr⟩,left_,right_⟩ := refs
    change RBNode.node c (contents f l) (f v.data) (contents f r)=RBNode.node c (contents g l) (g v.data) (contents g r)
    rw [il left_,ir right_,ptr,agree i hi]

def extendRead (read : Word → Nbr) (a : ℕ) (v : Nbr) := Function.update read (.ptr a) v

theorem extend_agrees {ids : Finset ℕ} {a} (read : Word → Nbr) (v : Nbr) (miss : a∉ids) :
    handlesRead ids (extendRead read a v) read :=
  fun i hi => Function.update_of_ne (show (Word.ptr i)≠.ptr a by simpa using (fun e => miss (e ▸ hi) : i≠a)) ..

theorem Chain.addRow {h ids read t} (old : Chain h ids read t) {a : ℕ} (fresh : a∉h.keys) (v : Nbr) {l r : Word}
    (ll : Links ids read l v.prev) (rr : Links ids read r v.next) :
    let k := h.insert a (row (.scalar v.point.1) (.scalar v.point.2) l r)
    Chain k (insert a ids) (extendRead read a v) t := by
  let k := h.insert a (row (.scalar v.point.1) (.scalar v.point.2) l r)
  have missing : a∉ids := fun hi => fresh (old.catalog.live hi)
  have oldRow (i) (hi : i∈h.keys) : k.lookup i=h.lookup i :=
    Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ hi))
  have newest : extendRead read a v (.ptr a)=v := Function.update_self ..
  have agree := extend_agrees read v missing
  have cat : Catalog k (insert a ids) (extendRead read a v) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | mem
    · dsimp only;rw [newest]
      exact ⟨l,r,Finmap.lookup_insert _,ll.extend _ _ missing,rr.extend _ _ missing⟩
    · dsimp only;rw [agree i mem]
      obtain ⟨lo,up,rd,ll',rr'⟩ := old.catalog i mem
      exact ⟨lo,up,(oldRow i (old.catalog.live mem)).trans rd,ll'.extend _ _ missing,rr'.extend _ _ missing⟩
  refine ⟨⟨old.index.stored.mono (fun i hi => oldRow i (old.index.stored.live hi)),old.index.separate,cat.table,?_,?_⟩,cat⟩
  · apply All_def.mpr
    intro z hz
    obtain ⟨i,in_,ptr⟩ := All_def.mp old.index.references z hz
    exact ⟨i,Finset.mem_insert_of_mem in_,ptr⟩
  · exact Finset.disjoint_insert_left.mpr ⟨fun h => fresh (old.index.stored.live h),old.index.disjoint⟩

end DCH.Incremental.NeighborPayload

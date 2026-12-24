module

public import DCH.Parametric.TicketTreeModel
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Publishing a fresh payload preserves the old map and all previously
issued references. The red-black tree can now accept the reference. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {h : Rows} {d : Directory} {b : TicketBook}

def Directory.add (d : Directory) (a : ℕ) (v : Data) : Directory :=
  ⟨d.tree,insert a d.ids,Function.update d.read (.ptr a) v,Function.update d.owner a (.scalar v.2)⟩

def Records (h : Rows) (d : Directory) :=
  ∀ i∈d.ids,h.lookup i=some (d.row i)

theorem At.resident (at_ : At h d b) : d.ids ⊆ h.keys :=
  fun i hi => Finmap.mem_of_lookup_eq_some (at_.rows i hi)

theorem At.records (at_ : At h d b) {a : ℕ} (free : a∉h.keys) (v : Data) :
    Records (h.insert a (encode v)) (d.add a v) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with eq | m
  · subst i;simp [Directory.add,Directory.row,encode]
  · have ne : i≠a := fun e => free (e ▸ at_.resident m)
    simp only [Finmap.lookup_insert_of_ne _ ne,at_.rows i m,Directory.add,Directory.row,Function.update_of_ne ne,
      Function.update_of_ne (show Word.ptr i≠.ptr a by simp [ne])]

theorem table_of_records {q : Directory} (rs : Records h q) :
    pointProbe.Table h q.ids (Prod.fst ∘ q.read) :=
  fun i m => ⟨_,rs i m,rfl,rfl⟩

theorem references_extend {t : Tree} {ids : Finset ℕ} (refs : References ids t) (a : ℕ) :
    References (insert a ids) t := by
  induction t with
  | nil => trivial
  | node c l v r il ir =>
    obtain ⟨⟨i,m,e⟩,ll,rr⟩ := refs
    exact ⟨⟨i,Finset.mem_insert_of_mem m,e⟩,il ll,ir rr⟩

theorem At.enlarge (at_ : At h d b) {a : ℕ} (free : a∉h.keys) (v : Data) :
    pointProbe.Index (Prod.fst ∘ (d.add a v).read) (insert a d.ids)
      (h.insert a (encode v)) d.tree := by
  have miss : a∉names d.tree := fun m => free (at_.index.stored.live m)
  refine ⟨at_.index.stored.mono (fun i hi => Finmap.lookup_insert_of_ne _ (fun e => miss (e ▸ hi))),
    at_.index.separate,table_of_records (at_.records free v),
    references_extend at_.index.references a,?_⟩
  exact Finset.disjoint_insert_left.mpr ⟨miss,at_.index.disjoint⟩

theorem At.agree (at_ : At h d b) {a : ℕ} (free : a∉h.keys) (v : Data)
    {i : ℕ} (hi : i∈d.ids) :
    (d.add a v).read (.ptr i)=d.read (.ptr i) := by
  have ne : i≠a := fun e => free (e ▸ at_.resident hi)
  exact Function.update_of_ne (by simp [ne]) ..

theorem At.contents_add (at_ : At h d b) {a : ℕ} (free : a∉h.keys) (v : Data) :
    contents (d.add a v).read d.tree=b.index.1 := by
  rw [←at_.model]
  suffices ∀ t,References d.ids t → contents (d.add a v).read t=contents d.read t from
    this _ at_.index.references
  intro t refs
  induction t with
  | nil => rfl
  | node c l y r il ir =>
    obtain ⟨⟨i,m,e⟩,ll,rr⟩ := refs
    simp only [contents,RBNode.map,e,at_.agree free v m] at *
    rw [il ll,ir rr]

end DCH.Parametric.Outer.Catalog.TicketTree

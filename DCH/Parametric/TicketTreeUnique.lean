module

public import DCH.Parametric.TicketTreeTagged
import Mathlib.Tactic

/-! The physical payload directory has one row per coordinate, even when
an erased point returns and the caller changes its current owner. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {h frame k : ArenaRows} {s t : Full} {b : TicketBook} {d e : Directory} {p : Point}

def Directory.coord (d : Directory) (i : ℕ) := ofLex (d.read (.ptr i)).1

structure Unique (d : Directory) (b : TicketBook) : Prop where
  named : ∀i∈d.ids,d.coord i∈b.domain
  unique : ∀i∈d.ids,∀j∈d.ids,d.coord i=d.coord j → i=j

theorem Unique.empty : Unique TicketTree.empty TicketBook.empty := by
  constructor <;> simp [TicketTree.empty]

theorem Output.coord {q} (r : Output h frame t d q p k e) {i} (m : i∈d.ids) :
    e.coord i=d.coord i := by unfold Directory.coord;rw [r.stable i m]

theorem Output.span (start : Local h s d b) (old : Unique d b)
    (r : Output h frame t d (b.intern p).ret p k e) {a}
    (mem : a∈e.ids) (key : e.coord a=p) : e.ids=insert a d.ids := by
  have sub : insert a d.ids ⊆ e.ids :=
    Finset.insert_subset_iff.mpr ⟨mem,fun i hi => (r.survives i hi).1⟩
  apply (Finset.eq_of_subset_of_card_le sub _).symm
  rw [r.local_.model.count]
  by_cases prior : a∈d.ids
  · have has : p∈b.domain := key ▸ (r.coord prior).symm ▸ old.named a prior
    obtain ⟨i,read⟩ := has
    have same : (b.intern p).ret=b := by
      simp [TicketBook.intern,(LineMap.lookup_ok ..).1,read]
    rw [same,Finset.insert_eq_of_mem prior,start.model.count]
  · rw [Finset.card_insert_of_notMem prior,start.model.count]
    exact (b.intern_ok p).2.2.1

theorem Output.unique (start : Local h s d b) (old : Unique d b)
    (r : Output h frame t d (b.intern p).ret p k e) : Unique e (b.intern p).ret := by
  obtain ⟨a,mem,_,rd⟩ := r.located
  have key : e.coord a=p := by simp [Directory.coord,rd]
  have span := r.span start old mem key
  have known (i) (hi : i∈d.ids) : e.coord i∈b.domain := by
    rw [r.coord hi];exact old.named _ hi
  have same (i) (hi : i∈d.ids) (eq : e.coord i=p) : a∈d.ids := by
    obtain ⟨x,read⟩ := (show p∈b.domain by rw [←eq];exact known _ hi)
    have no : (b.intern p).ret=b := by
      simp [TicketBook.intern,(LineMap.lookup_ok ..).1,read]
    by_contra miss
    have count := r.local_.model.count
    rw [span,Finset.card_insert_of_notMem miss,start.model.count,no] at count
    omega
  constructor
  · intro i hi
    rw [span] at hi
    rcases Finset.mem_insert.mp hi with rfl|m
    · rw [key];exact (b.intern_ok p).2.1
    exact (b.intern_ok p).1.old (known _ m)
  · intro i hi j hj eq
    have old_ (u v) (hu : u∈d.ids) (hv : v∈d.ids) (h : e.coord u=e.coord v) : u=v :=
      old.unique _ hu _ hv (by rw [←r.coord hu,←r.coord hv,h])
    rw [span] at hi hj
    rcases Finset.mem_insert.mp hi with rfl|im <;> rcases Finset.mem_insert.mp hj with rfl|jm
    · rfl
    · exact old_ _ _ (same _ jm (eq.symm.trans key)) jm eq
    · exact old_ _ _ im (same _ im (eq.trans key)) eq
    · exact old_ _ _ im jm eq

end DCH.Parametric.Outer.Catalog.TicketTree

module

public import DCH.Hull.ChartLineSelect
import Mathlib.Tactic

/-! Relate the machine's counter test to the ticket table, including erasure followed by reinsertion. -/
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

theorem lookup (B : TicketBook) (p : Point) :
    let b := (B.intern p).ret
    (B.next=b.tag p ↔ p∉B.domain) ∧ next B.next (b.tag p)=b.next ∧ b.domain=insert p B.domain := by
  have look := (Kinetic.LineMap.lookup_ok B.index p).1
  dsimp only
  cases read : B.index.find? (toLex p) with
  | some i =>
    have mem : p∈B.domain := ⟨i,read⟩
    have eq : (B.intern p).ret=B := by simp [TicketBook.intern,look,read]
    rw [eq]
    have less := (B.named mem).1
    exact ⟨iff_of_false (Ne.symm less.ne) (not_not.mpr mem),
      by rw [next,ite_eq_right (Ne.symm less.ne)],(Set.insert_eq_of_mem mem).symm⟩
  | none =>
    have miss : p∉B.domain := by rintro ⟨i,hi⟩;rw [read] at hi;contradiction
    have eq : (B.intern p).ret=B.push p := by simp [TicketBook.intern,look,read]
    have tag : (B.push p).tag p=B.next := by
      simp only [TicketBook.push,TicketBook.tag,Kinetic.LineMap.read_write]
      rfl
    rw [eq,tag]
    refine ⟨iff_of_true rfl miss,by simp [next,TicketBook.push],?_⟩
    ext q
    by_cases h : q=p
    · subst q;exact iff_of_true (eq ▸ (B.intern_ok p).2.1) (Set.mem_insert p _)
    · simp [TicketBook.domain,TicketBook.push,Kinetic.LineMap.read_write,h]

theorem named_inj (B : TicketBook) : Set.InjOn B.tag B.domain := by
  intro p hp q hq eq
  exact (B.named hp).2.symm.trans ((congrArg B.decode eq).trans (B.named hq).2)

end DCH.Primal.Physical.ChartIndex.Buckets.Lines

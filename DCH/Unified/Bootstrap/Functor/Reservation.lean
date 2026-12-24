module

public import DCH.Unified.Bootstrap.Functor.TailClosure
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {m : Rows 12} {ticket : ℕ} {site : AddSite m ts ticket}

def bookRows (s : AddStore J) (site : AddSite m ts ticket) :=
  reserved J s m site.header site.anchor ticket (site.row 0)

structure Reserved (s : AddStore J) (site : AddSite m ts ticket) : Prop where
  dest : scratchAddr J s ∉ m
  cell : cellAddr J s ∉ m
  apart : cellAddr J s ≠ scratchAddr J s
  keys : (bookRows s site).keys = insert (cellAddr J s) (insert (scratchAddr J s) m.keys)
  blank : (bookRows s site).lookup (scratchAddr J s) = some (fun _ => .nil)
  scan : (bookRows s site).lookup (cellAddr J s) =
    some (pairRow (.ptr ticket, site.row 0) .nil)
  other : ∀ i, i ≠ site.header → ∀ r, m.lookup i = some r →
    (bookRows s site).lookup i = some r ∨
    (bookRows s site).lookup i = some (Function.update r 2 (.ptr (cellAddr J s)))

theorem linked_other {i hdr anchor cell : ℕ} {r} {next : Word}
    (ne : i ≠ hdr) (rd : m.lookup i = some r) (neq : i ≠ cell)
    (valid : neighbor m next) :
    (linked m hdr anchor ticket cell next).lookup i = some r ∨
    (linked m hdr anchor ticket cell next).lookup i = some (Function.update r 2 (.ptr cell)) := by
  let h := putField (m.insert cell (pairRow (.ptr ticket, next) .nil)) hdr 0 (.ptr cell)
  have hit : h.lookup i = some r := by rw [show h = _ from rfl, putField_other ne,
    Finmap.lookup_insert_of_ne _ neq, rd]
  rcases valid with rfl | ⟨k, _, rfl⟩
  · have read := (putField_other (m := h) ne 1 (.ptr cell)).trans hit
    change (putField _ anchor 2 (.ptr cell)).lookup i = _ ∨
      (putField _ anchor 2 (.ptr cell)).lookup i = _
    by_cases e : i = anchor
    · subst i; exact .inr (putField_read read _ _)
    · exact .inl ((putField_other e _ _).trans read)
  · by_cases e : i = k
    · subst k; exact .inr (putField_read hit _ _)
    · exact .inl ((putField_other e _ _).trans hit)

theorem reservation (sub : ∀ i ∈ m, i ∈ s.heap) (site : AddSite m ts ticket) :
    Reserved s site := by
  let d := scratchAddr J s
  let g := cellAddr J s
  let m' := m.insert d (fun _ => .nil)
  have fd : d ∉ m := fun h => fresh_notMem _ (Finmap.mem_keys.mpr (sub _ h))
  have fg : g ∉ m' := by
    intro h
    apply fresh_notMem (s.heap.insert d (fun _ => .nil))
    exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr ((Finmap.mem_insert.mp h).imp_right (sub _)))
  have ng : g ∉ m := fun h => fg (Finmap.mem_insert.mpr (.inr h))
  have diff : g ≠ d := fun eq => fg (Finmap.mem_insert.mpr (.inl eq))
  have hd := Finmap.mem_of_lookup_eq_some site.read
  have valid : neighbor m' (site.row 0) := by
    rcases site.next with h | ⟨i, hi, ptr⟩
    · exact .inl h
    · exact .inr ⟨i, Finmap.mem_insert.mpr (.inr hi), ptr⟩
  refine ⟨fd, ng, diff, ?_, ?_, ?_, ?_⟩
  · have hm : site.header ∈ m' := Finmap.mem_insert.mpr (.inr hd)
    have am : site.anchor ∈ m' := Finmap.mem_insert.mpr (.inr site.endMem)
    change (linked m' site.header site.anchor ticket g (site.row 0)).keys = _
    rcases valid with h | ⟨i, hi, ptr⟩
    · rw [h, linked, backRows, ite_eq_left rfl, updateNeighbor, putField_keys
        (putField_mem (putField_mem (Finmap.mem_insert.mpr (.inr am)))),
        putField_keys (putField_mem (Finmap.mem_insert.mpr (.inr hm))),
        putField_keys (Finmap.mem_insert.mpr (.inr hm)), PolyNavAlloc.rows_keys_insert,
        PolyNavAlloc.rows_keys_insert]
      simp
    · rw [ptr, linked, backRows, ite_eq_right (by simp), updateNeighbor,
        putField_keys (putField_mem (Finmap.mem_insert.mpr (.inr hi))),
        putField_keys (Finmap.mem_insert.mpr (.inr hm)), PolyNavAlloc.rows_keys_insert,
        PolyNavAlloc.rows_keys_insert]
  · have ne (i) (hi : i ∈ m) : d ≠ i := fun e => fd (e.symm ▸ hi)
    change (linked m' site.header site.anchor ticket g (site.row 0)).lookup d = _
    rcases site.next with h | ⟨i, hi, ptr⟩
    · rw [h, linked, backRows, ite_eq_left rfl, updateNeighbor, putField_other (ne _ site.endMem),
        putField_other (ne _ hd), putField_other (ne _ hd), Finmap.lookup_insert_of_ne _ diff.symm,
        Finmap.lookup_insert]
      simp
    · rw [ptr, linked, backRows, ite_eq_right (by simp), updateNeighbor, putField_other (ne _ hi),
        putField_other (ne _ hd), Finmap.lookup_insert_of_ne _ diff.symm, Finmap.lookup_insert]
  · have ne (i) (hi : i ∈ m) : g ≠ i := fun e => ng (e.symm ▸ hi)
    change (linked m' site.header site.anchor ticket g (site.row 0)).lookup g = _
    rcases site.next with h | ⟨i, hi, ptr⟩
    · rw [h, linked, backRows, ite_eq_left rfl, updateNeighbor, putField_other (ne _ site.endMem),
        putField_other (ne _ hd), putField_other (ne _ hd), Finmap.lookup_insert]
      simp
    · rw [ptr, linked, backRows, ite_eq_right (by simp), updateNeighbor, putField_other (ne _ hi),
        putField_other (ne _ hd), Finmap.lookup_insert]
  · intro i ne r rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    exact linked_other ne (by rw [Finmap.lookup_insert_of_ne _ (show i ≠ d from
      fun e => fd (e ▸ mem)), rd]) (fun e => ng (show cellAddr J s ∈ m from e ▸ mem)) valid

end DCH.Unified.Bootstrap.Functor

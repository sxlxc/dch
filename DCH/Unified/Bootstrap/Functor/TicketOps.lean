module

public import DCH.Unified.Bootstrap.Functor.TicketPort
import Mathlib.Tactic

/-! Lookup and insertion in the active epoch. The frame can include the
entire remaining heap, including the primary and navigation rows. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {p : Point} {frame : Rows 12}

def lookupPoint := withPoint ticketLookup12 (M := M) (hp := hp) (X := X)
def internPoint := withPoint ticketIntern12 (M := M) (hp := hp) (X := X)

theorem lookupPoint_runs (ok : Valid J cp u x amount) (s : Mem J S)
    (heap : s.heap = x.tickets ∪ frame) (sep : x.tickets.Disjoint frame)
    (fits : u.data.count ≤ 2 ^ (j+1)) (live : p ∈ u.data.live)
    (args : ∀ k, s.reg (saved J S k) = x.bank k)
    (hx : s.reg (low J S (rX 2)) = .scalar p.1) (hy : s.reg (low J S (rY 2)) = .scalar p.2) :
    ∃ t, (lookupPoint J S).Runs s t (5 + ticketLookupRate * (j+1)) s.size ∧ t.heap = s.heap ∧
      Apart s t ∧ BookAt t x.tickets u.book x.dir ∧
      t.reg (ticketMap J S 18) = .ptr (x.dir.tkAddr (u.book.tag p)) := by
  obtain ⟨v, copy, eq, kept, book, ax, ay⟩ := copyPoint_runs s (bookAt_input ok args) hx hy
  obtain ⟨z, go, out, bz, _, _, _, hit, _⟩ := ticketLookup12_runs
    (RegisterMap.gather (ticketMap J S) v) (eq.trans heap) sep book (u.allocated.trans fits) ax ay
  obtain ⟨t, run, ht, keep, result, inside⟩ := finishTicket copy kept go bz
  have size : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) eq
  exact ⟨t, run.mono le_rfl (max_le le_rfl size.le), ht.trans (out.trans eq), keep, result,
    (inside 18).trans (hit (live_named u live))⟩

structure Issued (J : PhysJoinDelete M) (u : Phase M hp j) (x : Image S j) (p : Point)
    (ts : Rows 12) (dir : TicketState) (t : Mem J S) : Prop where
  book : BookAt t ts (u.book.intern p).ret dir
  addr : t.reg (ticketMap J S 18) = .ptr (dir.tkAddr ((u.book.intern p).ret.tag p))
  flag : t.reg (ticketMap J S 25) = if p ∈ u.book.domain then .nil else .scalar 1
  marks : MarkExtension x.tickets ts
  stable : ∀ q ∈ u.book.domain, dir.tkAddr ((u.book.intern p).ret.tag q) = x.dir.tkAddr (u.book.tag q)
  ids : ∀ i ∈ x.dir.d.ids, ts.lookup i = x.tickets.lookup i
  same : ∀ i ∈ x.tickets.keys, ∀ row row', x.tickets.lookup i = some row → ts.lookup i = some row' →
    ∀ k : Fin 6, row' (Fin.natAdd 6 k) = row (Fin.natAdd 6 k)
  fresh : ∀ i ∈ ts.keys \ x.tickets.keys, ∀ row', ts.lookup i = some row' →
    ∀ k : Fin 6, row' (Fin.natAdd 6 k) = .nil
  primary : ∃ clean, PrimaryRep12 J u.data.frame (u.book.intern p).ret dir.tkAddr ts x.prim x.head
    {x.layout with clean := clean}

theorem internPoint_runs (ok : Valid J cp u x amount) (s : Mem J S)
    (heap : s.heap = x.tickets ∪ frame) (sep : x.tickets.Disjoint frame)
    (fits : u.data.count + 1 ≤ 2 ^ (j+1))
    (args : ∀ k, s.reg (saved J S k) = x.bank k)
    (hx : s.reg (low J S (rX 2)) = .scalar p.1) (hy : s.reg (low J S (rY 2)) = .scalar p.2) :
    ∃ t ts dir, (internPoint J S).Runs s t (5 + ticketInternRate * (j+1)) (s.size + 3) ∧
      t.heap = ts ∪ frame ∧ ts.Disjoint frame ∧ Apart s t ∧ Issued J u x p ts dir t := by
  obtain ⟨v, copy, eq, kept, book, ax, ay⟩ := copyPoint_runs s (bookAt_input ok args) hx hy
  obtain ⟨z, ts, dir, work, go, pay, out, dis, bz, addr, flag, inc, stable, ids, same, fresh⟩ :=
    ticketIntern12_runs (RegisterMap.gather (ticketMap J S) v) (eq.trans heap) sep book
      (u.allocated.trans ((Nat.le_succ _).trans fits)) ax ay
  obtain ⟨t, run, ht, keep, result, inside⟩ := finishTicket copy kept go bz
  have size : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) eq
  have marks := extend_marks inc same fresh
  refine ⟨t, ts, dir, run.mono (Nat.add_le_add_left pay _) ?_, ht.trans out, dis, keep, result,
    (inside 18).trans addr, (inside 25).trans flag, marks, stable, ids, same, fresh,
    rebase_primary u ok.primary (u.book.intern_ok p).1 bz marks stable⟩
  change max s.size (v.size + 3) ≤ s.size + 3
  omega

end DCH.Unified.Bootstrap.Functor

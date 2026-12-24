module

public import DCH.Unified.Bootstrap.Functor.EraseHeap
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


open JoinDelete.Physical (Directory)
variable {v w : Slot j} {p q : Point} {i k : ℕ} {r : Fin 12 → Word} {m rest f : Rows 12}
  {z : Site v p (x.dir.tkAddr (u.book.tag p)) x.layout.metadata x.tickets}

open Outer Outer.Catalog
variable {idx : Address} {cell : Cell (epochHeight j)} {e : u.data.frame.Erasure idx cell}
  {site : Site v cell.line (x.dir.tkAddr (u.book.tag cell.line)) x.layout.metadata x.tickets}


open IntervalTree.Sentinels.Symbolic

def eraseRate (J : PhysJoinDelete M) := deleteRate + J.C + 90

theorem erase_run (ok : Valid J cp u x amount) {s : Mem J S}
    (e : u.data.frame.Erasure idx cell)
    (lookup : u.data.frame.epoch.head.directory.cells idx = some cell) (alive : cell.live = true)
    (live : cell.line ∈ u.data.live) (heap : s.heap = x.data ∪ f) (dis : x.data.Disjoint f)
    (book : BookAt s x.tickets u.book x.dir)
    (bank : ∀ k : Fin 16, 4 ≤ k.val → s.reg (saved J S k) = x.bank k)
    (arg : s.reg (ticketMap J S 18) = .ptr (x.dir.tkAddr (u.book.tag cell.line))) :
    ∃ t ts pool, ∃ l : Layout j, ∃ desk work,
      (erasePrimary J S).Runs s t (2 * CatalogRegs J + 8 + work)
        (eraseLimit J s.size u.data.count e.data.patch) ∧
      work + l.bank J ≤ x.layout.bank J + eraseRate J * (j+1) ∧
      HandOff t.heap ts x.rest pool (primaryRows l) f ∧ Sent s t desk (.ptr l.anchor) ∧
      BookAt t ts u.book x.dir ∧ SameTicketFields x.tickets ts ∧ ts.keys = x.tickets.keys ∧
      PrimaryRep12 J e.after u.book x.dir.tkAddr ts (primaryRows l) x.head l ∧
      RankShape l ∧ Tidy l ∧ l.points = x.layout.points.filter (· != cell.line) ∧
      l.buckets = x.layout.buckets ∧
      Calls12 x.dir.tkAddr u.book ts pool desk ((e.data.symbolic u.book.tag).map (RecordKeys.Call.named u.book.tag)) ∧
      pool.keys.card = eraseRows e.data.patch := by
  obtain ⟨v, z, sel⟩ := ok.select live
  obtain ⟨stored, _⟩ := ok.primary.slots.focus sel.member
  have aligned := ok.primary.matchesFrame _ sel.member
  have owner := aligned.owner lookup alive sel.live
  have weight : v.weight ≤ u.data.frame.epoch.count := by
    rw [← ok.primary.weight]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem sel.member)
  obtain ⟨rest, repl⟩ := replace_slot (sel.slots ok) sel.member
    (by rw [← ids_eq]; exact slot_names ok) (slot_routes ok)
  obtain ⟨input, sep, tf, ofr, nf⟩ := erase_input ok heap dis
  obtain ⟨head, ticket, anchor, width, nil⟩ := erase_ports bank arg
  have rows := repl.split
  rw [rows] at input sep tf ofr
  simp only [rows_disjoint_union_left] at ofr
  obtain ⟨bf, cf, rf⟩ := ofr
  rw [rows_union_assoc v.blockRows, rows_union_assoc v.chunkRows, ← rows_union_assoc rest] at input sep tf
  have block : v.blockRows.Disjoint (v.chunkRows ∪ (rest ∪ x.rest ∪ f)) := by
    rw [rows_union_assoc rest, ← rows_union_assoc v.chunkRows]
    exact rows_disjoint_union_right.mpr ⟨repl.block, bf⟩
  have tree : v.chunkRows.Disjoint (rest ∪ x.rest ∪ f) := by
    rw [rows_union_assoc rest]; exact rows_disjoint_union_right.mpr ⟨repl.chunk, cf⟩
  have frame := rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp rf).2, nf⟩
  unfold BookAt at book
  obtain ⟨y, w, pool, work, run, cost, out, dm, dt, dc, dw, db, keys, newBook, post,
    addr, route, root, handles, mass, _, lines, chunks, journal, card⟩ :=
    primaryErase12_runs J _ e v book z ok.primary.large stored aligned owner sel.live weight input sep tf
      block tree frame (sel.inside ok rows) (head.trans (congrArg Word.ptr sel.header.symm))
      ticket (anchor.trans (congrArg Word.ptr sel.anchor.symm)) width nil
  obtain ⟨t, go, ht, sent⟩ := erase_dispatch run
  obtain ⟨handoff, apart⟩ := erase_hand (ht.trans out) dm dt dc dw db frame (rows_disjoint_union_right.mp rf).1
  have erased := derive_erased e lookup alive ok.primary.large Rebuild.logBudget_mono ok.primary.matchesFrame
    ok.primary.routes (slot_routes ok) sel.member owner addr route mass lines chunks
  simp only [rows_disjoint_union_right] at dw db
  have slots := repl.commit w addr root mass post (rows_disjoint_union_right.mpr ⟨dw.1, dw.2.1.1⟩) db.1.1
  obtain ⟨clean, rep, sh, tidy, anc⟩ := sel.primary ok erased handles slots apart keys
  refine ⟨t, z.cleaned, pool, revised x z w rest clean, deskOf J y.base, work, go.mono le_rfl ?_,
    erase_bank _ (slot_routes ok) sel.member mass cost, handoff, ?_, sent_book sent newBook,
    z.preserve, sel.keys.2, rep, sh, tidy, rfl, rfl, journal, card⟩
  · unfold eraseLimit
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left weight _)) _) _) _
  · rw [anc, ← show s.reg (saved J S 5) = .ptr x.layout.anchor from bank 5 (by decide)]
    exact sent

end DCH.Unified.Bootstrap.Functor

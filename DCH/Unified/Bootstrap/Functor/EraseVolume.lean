module

public import DCH.Unified.Bootstrap.Functor.EraseRun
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
open IntervalTree Sentinels.Symbolic ChainTree PrimaryCallList FunctorEpoch


theorem stream_count (a b : Option Point) (ps : List Point) :
    (Sentinels.Symbolic.arcStream a b ps).ret.length = ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact congrArg Nat.succ (ih (some p))

theorem report_count (tag : Point → ℕ) (a b : Option Point) (ps : List (List Point)) :
    totalArcs ((describe a b ps).ret.map (RecordKeys.Report.named tag)) = ps.flatten.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons xs ps ih =>
    cases xs with
    | nil => exact ih a
    | cons p xs =>
      rw [describe, List.map_cons, totalArcs, RecordKeys.Report.named, List.length_map, stream_count,
        ih, List.flatten_cons, List.length_append]

theorem report_volume (tag : Point → ℕ) (a b : Option Point) (pcs : List Piece) :
    totalArcs ((symbolicReports a b pcs).map (RecordKeys.Report.named tag)) =
      (pcs.flatMap Piece.points).length := report_count tag a b _

theorem piece_volume {tr L R pcs h lines} (rep : Represents tr lines h)
    (eq : sequence tr = L ++ pcs ++ R) :
    totalPts (pcs.map Piece.points) ≤ lines.card ∧ (pcs.flatMap Piece.points).length ≤ lines.card := by
  have chain : (sequence tr).flatMap Piece.points = UpperChain lines := rep.1
  have bound := chain_size lines
  rw [← chain, eq, List.flatMap_append, List.flatMap_append, List.length_append,
    List.length_append] at bound
  rw [totalPts, ← List.length_flatten]
  change (pcs.flatMap Piece.points).length ≤ _ ∧ _
  omega

theorem issued_volume (b : TicketBook) {tr lines h} (rep : Represents tr lines h)
    (base : ℕ) (pos : 0 < h) (p : Point) :
    let patch := issuedPatch tr base h lines p
    erasePeak patch ≤ 10 * lines.card + 6 ∧ runArcs (eraseJournal b p patch) ≤ lines.card := by
  unfold issuedPatch
  split
  next live =>
    obtain ⟨after, ⟨L, R, before, post, _⟩, _⟩ :=
      Outer.Catalog.update_ok tr lines _ base pos rep p live _ rfl
    have gone := (piece_volume rep before).1
    obtain ⟨made, born⟩ := piece_volume after post
    have sub := Finset.card_le_card (Finset.erase_subset p lines)
    have count := count_le_points (Outer.Catalog.update tr base h p
      (JoinDelete.newlyVisible lines (lines.erase p))).ret.born
    simp only [erasePeak, Option.map_some, Option.getD_some, eraseJournal, Option.toList_some,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, runArcs, patchCall, callArcs,
      List.sum_cons, List.sum_nil, report_volume]
    omega
  next => exact ⟨by change 1 ≤ _; omega, Nat.zero_le _⟩

theorem erase_volume (ok : Valid J cp u x amount) (e : u.data.frame.Erasure idx cell)
    (lookup : u.data.frame.epoch.head.directory.cells idx = some cell) (alive : cell.live = true)
    (live : cell.line ∈ u.data.live) :
    erasePeak e.data.patch ≤ 10 * u.data.count + 6 ∧
    runArcs ((e.data.symbolic u.book.tag).map (RecordKeys.Call.named u.book.tag)) ≤ u.data.count := by
  obtain ⟨v, z, sel⟩ := ok.select live
  have aligned := ok.primary.matchesFrame _ sel.member
  have owner := aligned.owner lookup alive sel.live
  obtain ⟨st, _⟩ := ok.primary.slots.focus sel.member
  have weight : v.weight ≤ u.data.frame.epoch.count := by
    rw [← ok.primary.weight]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem sel.member)
  have le := (Finset.card_le_card (J.live_sub_hist st.1)).trans ((J.hist_le_weight st.1).trans weight)
  rw [aligned.1, owner] at le
  obtain ⟨patch, calls⟩ := erasure_journal_eq e u.book
  rw [patch, ← calls]
  obtain ⟨peak, arcs⟩ := issued_volume u.book (u.data.frame.valid cell.slot) u.data.frame.fresh
    (Nat.add_pos_left (by decide) _) cell.line
  exact ⟨peak.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _), arcs.trans le⟩

end DCH.Unified.Bootstrap.Functor

module

public import DCH.Unified.Bootstrap.Functor.CommitLayout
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


theorem Selected.revised_marks (sel : Selected u x cell.line v site) (ok : Valid J cp u x amount)
    (after : Erased e x.layout.ranks v w) (handles : w.handle = v.handle) :
    MarkSet u.book x.dir.tkAddr site.cleaned e.after.epoch.lines (changeRanks v w x.layout.ranks).flatten
      (x.layout.points.filter (· != cell.line)) (shortened x.layout site.cell) := by
  rw [e.geometry, change_flatten]
  intro q hq
  obtain ⟨r, rd, marks⟩ := sel.marks ok q hq
  refine ⟨_, rd, ?_⟩
  split
  next live =>
    rw [ite_eq_left live] at marks
    obtain ⟨a, ha, own, hand, slot, scan⟩ := marks
    have eq : (changeSlot v w a).handle = a.handle := by
      unfold changeSlot
      split
      next h => rw [handles, List.inj_on_of_nodup_map (slot_routes ok) ha sel.member h]
      next => rfl
    exact ⟨_, List.mem_map_of_mem ha, (after.live a ha).symm ▸
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp live).1, own⟩,
      by rw [eq, hand], by rw [change_addr after.addr sel.member (slot_routes ok) _ ha, slot], scan⟩
  next dead => rwa [ite_eq_right dead] at marks

theorem Selected.primary (sel : Selected u x cell.line v site) (ok : Valid J cp u x amount)
    (after : Erased e x.layout.ranks v w)
    (handles : w.handle = v.handle)
    (slots : Slots12 J u.book x.dir.tkAddr site.cleaned.keys (committed site.meta w)
      (x.layout.ranks.flatten.map (changeSlot v w)) (w.chunkRows ∪ (w.blockRows ∪ rest)))
    (sep : (committed site.meta w).Disjoint (w.chunkRows ∪ (w.blockRows ∪ rest)))
    (keys : (committed site.meta w).keys = x.layout.metadata.keys.erase site.cell) :
    ∃ clean, let l := revised x site w rest clean
      PrimaryRep12 J e.after u.book x.dir.tkAddr site.cleaned (primaryRows l) x.head l ∧
      RankShape l ∧ Tidy l ∧ l.anchor = x.layout.anchor := by
  obtain ⟨clean, path, blank⟩ := sel.commit_path ok after.addr
  have spine := sel.revised_spine ok after.addr rest clean
  have miss : w.addr ∉ x.layout.buckets := by
    rw [after.addr]
    have nd := ok.primary.unique
    simp only [Layout.spine, List.nodup_cons, List.nodup_append] at nd
    exact fun h => nd.2.1.1.2.2 _ h _ (List.mem_map_of_mem sel.member) rfl
  have levels := commit_levels (sel.levels ok) (change_addr after.addr sel.member (slot_routes ok)) miss
  refine ⟨clean, ?_, after.shape ok.shape rfl rfl rfl, sel.revised_tidy ok after.addr rest clean, ?_⟩
  · refine ⟨ok.primary.large, rfl, rows_disjoint_comm sep, rfl, ?_, ?_, ?_, ok.primary.count,
      levels.fit, ?_, after.routesEq, ?_, after.correct, ?_, Nat.zero_le _, trivial,
      ?_, ok.primary.nodup.filter _, ?_, path, blank, sel.revised_marks ok after handles⟩
    · rw [spine, ← span_nil]
      apply (span_nil.mpr (sel.spine ok)).move
      intro i _ r rd
      obtain ⟨_, hit, fields⟩ := commit_keep w rd
      exact ⟨_, hit, fields 2 (by decide) (by decide) (by decide)⟩
    · rw [spine]; exact (sel.unique ok).1
    · rw [spine]
      exact keys.trans (sel.keys.1.symm.trans (sel.unique ok).2)
    · exact Levels.table (by rw [List.drop_zero]; exact levels)
    · rw [← change_flatten] at slots; exact slots
    · change ((changeRanks v w x.layout.ranks).flatten.map Slot.weight).sum = _
      rw [change_flatten, List.map_map, e.count, ← ok.primary.weight,
        List.map_congr_left (show ∀ a ∈ x.layout.ranks.flatten,
          (Slot.weight ∘ changeSlot v w) a = Slot.weight a from after.mass)]
    · rw [e.geometry]; exact sel.survivors ok
    · rw [e.count]; exact (List.length_filter_le _ _).trans ok.primary.length
  · apply Word.ptr.inj
    rw [anchor_eq, anchor_eq, sel.revised_before ok after.addr]

end DCH.Unified.Bootstrap.Functor

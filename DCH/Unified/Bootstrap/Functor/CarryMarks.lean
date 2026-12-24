module

public import DCH.Unified.Bootstrap.Functor.MarkTargets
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

variable {p : Point} {t : Mem J S} {i : ℕ} {w : Fin 12 → Word}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {f out : Rows 12} {base : ℕ}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j base p ts x.layout.metadata f s}

def KeepMarks (x : Image S j) (out : Rows 12) (h dest cell : ℕ) (targets : Finset ℕ) :=
  out.keys ⊆ targets ∧ x.rest.keys ⊆ targets ∧
  queueHandles (x.layout.ranks.flatten.map Slot.operand) ⊆ targets ∧
  (ids (pending x.layout.ranks).flatten).toFinset ⊆ targets ∧
  x.layout.scan.toFinset ⊆ targets ∧ h ∈ targets ∧ dest ∈ targets ∧ cell ∈ targets

theorem Issued.six_within (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (rd : ts.lookup i = some w) {a : ℕ} (ptr : w 6 = .ptr a) :
    a ∈ ts.keys ∪ x.rest.keys := by
  by_cases mem : i ∈ x.tickets.keys
  · obtain ⟨old, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    have eq : w 6 = old 6 := iss.same i mem old w read rd 0
    have inc := marks_six ok read (eq.symm.trans ptr)
    rw [Image.owned, Finmap.keys_union] at inc
    exact Finset.union_subset_union iss.marks.inc (Finset.Subset.refl _) inc
  · have nil : w 6 = .nil := iss.fresh i (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, mem⟩) w rd 0
    rw [nil] at ptr; contradiction

theorem Issued.carry_marks (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (plan : Planned J a site out)
    {targets : Finset ℕ} (keep : KeepMarks x out a.handle (scratchAddr J a.v) (cellAddr J a.v) targets) :
    Closed10 targets (out ∪ x.rest) := by
  obtain ⟨book, eq⟩ := planned_book iss.book plan
  obtain ⟨tickets, rest, handles, still, cells, h, dest, cell⟩ := keep
  have sub : ts.keys ∪ x.rest.keys ⊆ targets := Finset.union_subset (eq ▸ tickets) rest
  refine closed10_union ?_ ?_
  · intro i row read k address ptr
    by_cases low : k.val < 6
    · exact tickets (book.closed6 i row read ⟨k.val, low⟩ address ptr)
    obtain ⟨w, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (eq ▸
      (show i ∈ out.keys from Finmap.mem_of_lookup_eq_some read)))
    have changed := Option.some.inj (read.symm.trans (plan.effects J i w rd))
    subst row
    have high : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    by_cases hit : i = newAddr u dir p
    · rw [ite_eq_left hit] at ptr
      rcases high with rfl | rfl | rfl | rfl <;> simp [markRow] at ptr
      · exact sub (iss.six_within ok rd ptr)
      · exact ptr ▸ h
      · exact ptr ▸ dest
      · exact ptr ▸ cell
    rw [ite_eq_right hit] at ptr
    rcases iss.ticket_cases ok rd with ⟨a7, a8, a9⟩ | ⟨q, hq, rfl, v, mem, own, a7, a8, n, hn, a9⟩
    · split at ptr <;> rcases high with rfl | rfl | rfl | rfl <;>
        simp [a7, a8, a9] at ptr
      all_goals first | exact sub (iss.six_within ok rd ptr) | exact ptr ▸ dest
    · have hk := handles (live_handles.mpr ⟨v, mem, q, own, rfl⟩)
      have sk := cells (List.mem_toFinset.mpr (List.of_mem_zip hn).2)
      have stationary (miss : x.dir.tkAddr (u.book.tag q) ∉ site.moved) : v.addr ∈ targets := by
        rw [cut_ranks x.layout.ranks, List.flatten_append] at mem
        have vs := (List.mem_append.mp mem).resolve_left (mt
          (loc.listed_move ok hq (by rwa [cut_ranks x.layout.ranks, List.flatten_append]) own).mpr miss)
        apply still
        rw [ids_eq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem vs)
      split at ptr <;> rcases high with rfl | rfl | rfl | rfl <;>
        simp [a7, a8, a9] at ptr
      all_goals first | exact sub (iss.six_within ok rd ptr) | exact ptr ▸ hk | exact ptr ▸ sk |
        exact ptr ▸ dest | exact ptr ▸ stationary (by assumption)
  · intro i r rd k z ptr
    obtain ⟨_, _, _, _, path⟩ := ok.primary.path
    have inc := path.info.2.2.2.1
    have miss : i ∉ x.layout.clean := by
      intro mem
      exact ok.separate i (Finmap.mem_keys.mp (inc ▸ Finmap.mem_keys.mpr mem)) (Finmap.mem_of_lookup_eq_some rd)
    have hx := ok.cleanClosure i r (by rw [Finmap.lookup_union_right miss, rd]) k z ptr
    rw [Finmap.keys_union, inc] at hx
    exact sub (Finset.union_subset_union iss.marks.inc (Finset.Subset.refl _) hx)

end DCH.Unified.Bootstrap.Functor

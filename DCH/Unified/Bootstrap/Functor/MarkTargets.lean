module

public import DCH.Unified.Bootstrap.Functor.LiveSlots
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

theorem Valid.ticket_cases (ok : Valid J cp u x amount) (rd : x.tickets.lookup i = some w) :
    ClearMark w ∨ ∃ q ∈ x.layout.points, i = x.dir.tkAddr (u.book.tag q) ∧
      ∃ v ∈ x.layout.ranks.flatten, q ∈ v.live ∧ w 7 = .ptr (v.handle q) ∧
        w 8 = .ptr v.addr ∧ ∃ k, (q, k) ∈ x.layout.points.zip x.layout.scan ∧ w 9 = .ptr k := by
  by_cases hit : ∃ q ∈ x.layout.points, i = x.dir.tkAddr (u.book.tag q)
  · obtain ⟨q, hq, rfl⟩ := hit
    obtain ⟨live, known⟩ := ok.scan_named hq
    obtain ⟨r, read, mark⟩ := ok.primary.marks q known
    obtain rfl := Option.some.inj (read.symm.trans rd)
    rw [ite_eq_left live] at mark
    exact .inr ⟨q, hq, rfl, mark⟩
  · obtain ⟨_, _, _, _, path⟩ := ok.primary.path
    exact .inl (ok.primary.reset i w ((path_untouched path
      (fun p hp eq => hit ⟨p, hp, eq.symm⟩)).trans rd))

theorem Issued.ticket_cases (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (rd : ts.lookup i = some w) :
    ClearMark w ∨ ∃ q ∈ x.layout.points, i = x.dir.tkAddr (u.book.tag q) ∧
      ∃ v ∈ x.layout.ranks.flatten, q ∈ v.live ∧ w 7 = .ptr (v.handle q) ∧
        w 8 = .ptr v.addr ∧ ∃ k, (q, k) ∈ x.layout.points.zip x.layout.scan ∧ w 9 = .ptr k := by
  by_cases mem : i ∈ x.tickets.keys
  · obtain ⟨r, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    obtain ⟨a, b, c⟩ := iss.marks.same i r w read rd
    unfold ClearMark
    rw [a, b, c]
    exact ok.ticket_cases read
  · exact .inl (iss.marks.extra i w rd mem)

theorem Located.listed_move (loc : Located u x p dir site) (ok : Valid J cp u x amount)
    {q : Point} (live : q ∈ x.layout.points) {v : Slot j} (mem : v ∈ x.layout.ranks.flatten)
    (own : q ∈ v.live) :
    x.dir.tkAddr (u.book.tag q) ∈ site.moved ↔ v ∈ (consumed x.layout.ranks).flatten := by
  rw [loc.moves, List.mem_map]
  have sub (p) (h : p ∈ walkers x.layout) : p ∈ x.layout.points :=
    (List.takeWhile_prefix ..).subset h
  have all := ok.shape.walkers ok.primary.nodup
  constructor
  · rintro ⟨a, ha, eq⟩
    have same := ticket_injective ok.book (ok.scan_named (sub _ ha)).2 (ok.scan_named live).2 eq
    subst a
    obtain ⟨w, hw, pw⟩ := rankLive_mem.mp (all ▸ List.mem_toFinset.mpr ha)
    have inFull : w ∈ x.layout.ranks.flatten := by
      rw [cut_ranks x.layout.ranks, List.flatten_append]
      exact List.mem_append_left _ hw
    rwa [unique_owner ok (ok.scan_named live).1 mem inFull own pw]
  · intro h
    exact ⟨q, List.mem_toFinset.mp (all.symm ▸ rankLive_mem.mpr ⟨v, h, own⟩), rfl⟩

theorem marks_six (ok : Valid J cp u x amount)
    (rd : x.tickets.lookup i = some w) {a : ℕ} (ptr : w 6 = .ptr a) :
    a ∈ x.owned.keys := by
  obtain ⟨_, _, _, _, path⟩ := ok.primary.path
  obtain ⟨r, read, eq⟩ := path.info.2.2.2.2.2 i w rd
  have cl := ok.cleanClosure i r (by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read), read])
    6 a ((eq 6 (by decide) (by decide) (by decide)).trans ptr)
  rwa [Finmap.keys_union, path.info.2.2.2.1, ← Finmap.keys_union] at cl

end DCH.Unified.Bootstrap.Functor

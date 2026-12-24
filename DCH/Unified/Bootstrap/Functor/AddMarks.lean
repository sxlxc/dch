module

public import DCH.Unified.Bootstrap.Functor.Bindings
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

variable {p : Point} {t : Mem J S} {out f m : Rows 12}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s}
  {pre todo : List (List (Slot j))} {used todoIds : List ℕ}

variable {e : u.data.frame.Addition p} {v : Slot j} {y : AddStore J}
  {part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a}


theorem FinalCarry.marks (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site)
    (fresh : p ∉ u.data.live)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs) :
    MarkSet (u.book.intern p).ret dir.tkAddr part.markedRows e.after.epoch.lines
      (published x.layout v).flatten (p :: x.layout.points) (cellAddr J a.v :: x.layout.scan) := by
  rw [published_flatten, e.geometry]
  intro q hq
  by_cases eq : q = p
  · subst q
    obtain ⟨live, _, read⟩ := part.inserted ins
    exact ⟨_, read, by rw [ite_eq_left (Finset.mem_insert_self ..)]
                       exact ⟨v, List.mem_cons_self, live, by simp [markRow], by simp [markRow],
                         _, List.mem_cons_self, by simp [markRow]⟩⟩
  have different : dir.tkAddr ((u.book.intern p).ret.tag q) ≠ newAddr u dir p :=
    fun h => eq (ticket_injective iss.book hq (u.book.intern_ok p).2.1 h)
  obtain ⟨_, rep⟩ := iss.primary
  obtain ⟨row, read, marked⟩ := rep.marks q hq
  have changed := part.plan.effects J _ _ read
  rw [ite_eq_right different] at changed
  refine ⟨_, changed, ?_⟩
  by_cases live : q ∈ u.data.frame.epoch.lines
  · rw [ite_eq_left (Finset.mem_insert_of_mem live)]
    rw [ite_eq_left live] at marked
    obtain ⟨w, mem, own, h, owner, i, hi, cell⟩ := marked
    have pt := List.mem_toFinset.mp (ok.primary.live.symm ▸ live)
    rw [iss.stable q (ok.scan_named pt).2]
    by_cases move : w ∈ (consumed x.layout.ranks).flatten
    · rw [ite_eq_left ((loc.listed_move ok pt mem own).mpr move)]
      obtain ⟨alive, handle⟩ := final.binding ok fresh move own ins
      exact ⟨v, List.mem_cons_self, alive, by simp [handle, h], by simp [ins.address, AddSite.controls],
        i, .tail _ hi, by simp [cell]⟩
    · rw [ite_eq_right (mt (loc.listed_move ok pt mem own).mp move)]
      have rest : w ∈ (pending x.layout.ranks).flatten := by
        change w ∈ x.layout.ranks.flatten at mem
        rw [cut_ranks x.layout.ranks, List.flatten_append] at mem
        exact (List.mem_append.mp mem).resolve_left move
      exact ⟨w, .tail _ rest, own, h, owner, i, .tail _ hi, cell⟩
  · have dead := live
    rw [ite_eq_right (show q ∉ insert p u.data.frame.epoch.lines by simp [eq, dead])]
    rw [ite_eq_right dead] at marked
    have unmoved : dir.tkAddr ((u.book.intern p).ret.tag q) ∉ site.moved := by
      rw [loc.moves]
      intro hit
      obtain ⟨r, mem, same⟩ := List.mem_map.mp hit
      have alive := ok.scan_named (show r ∈ x.layout.points from (List.takeWhile_prefix ..).subset mem)
      have name := ticket_injective iss.book ((u.book.intern_ok p).1.old alive.2) hq
        ((iss.stable _ alive.2).trans same)
      exact dead (name ▸ alive.1)
    rw [ite_eq_right unmoved]
    exact marked

theorem FinalCarry.no_strays (part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a)
    (ok : Valid J cp u x amount) (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) :
    NoStrays (ticketDir (u.book.intern p).ret dir.tkAddr) part.markedRows (p :: x.layout.points) := by
  intro i r rd miss
  have keys := (planned_book iss.book part.plan).2
  have mem : i ∈ ts.keys := keys ▸ (show i ∈ part.markedRows.keys from Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨w, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  rw [List.map_cons, List.mem_cons, not_or] at miss
  obtain ⟨ne, outside⟩ := miss
  have absent (q) (h : q ∈ x.layout.points) : i ≠ x.dir.tkAddr (u.book.tag q) :=
    fun e => outside (List.mem_map.mpr ⟨q, h, (iss.stable _ (ok.scan_named h).2).trans e.symm⟩)
  have unmoved : i ∉ site.moved := by
    rw [loc.moves]
    intro hit
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp hit
    exact absent _ ((List.takeWhile_prefix ..).subset hq) eq.symm
  have eq := part.plan.effects J i w read
  change i ≠ dir.tkAddr ((u.book.intern p).ret.tag p) at ne
  rw [ite_eq_right ne, ite_eq_right unmoved] at eq
  obtain rfl := Option.some.inj (eq.symm.trans rd)
  rcases iss.ticket_cases ok read with blank | ⟨q, hq, name, _⟩
  · exact blank
  · exact (absent _ hq name).elim

end DCH.Unified.Bootstrap.Functor

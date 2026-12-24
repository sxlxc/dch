module

public import DCH.Unified.Bootstrap.Functor.UnlinkLayout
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


theorem zip_survivor {ps : List Point} {is : List ℕ} (nd : ps.Nodup) (unique : is.Nodup)
    (hit : (p, i) ∈ ps.zip is) (mem : (q, k) ∈ ps.zip is) (ne : q ≠ p) :
    (q, k) ∈ (ps.filter (· != p)).zip (is.filter (· != i)) := by
  induction ps generalizing is with
  | nil => simp at hit
  | cons a ps ih =>
    cases is with
    | nil => simp at hit
    | cons n is =>
      obtain ⟨out, tail⟩ := List.nodup_cons.mp nd
      obtain ⟨miss, uq⟩ := List.nodup_cons.mp unique
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hit
      rcases hit with ⟨rfl, rfl⟩ | hit
      · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
        rw [List.filter_eq_self.mpr (fun z hz => by simp [show z ≠ p from fun e => out (e ▸ hz)]),
          List.filter_eq_self.mpr (fun z hz => by simp [show z ≠ i from fun e => miss (e ▸ hz)])]
        exact (List.mem_cons.mp mem).resolve_left (fun e => ne (Prod.mk.inj e).1)
      · have diff : a ≠ p := fun e => out (e.symm ▸ (List.of_mem_zip hit).1)
        have no : n ≠ i := fun e => miss (e.symm ▸ (List.of_mem_zip hit).2)
        simp only [List.filter_cons, bne_iff_ne, ite_eq_left diff, ite_eq_left no, List.zip_cons_cons]
        exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (fun h => ih tail uq hit h))

theorem Selected.marks (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    MarkSet u.book x.dir.tkAddr z.cleaned (u.data.frame.epoch.lines.erase p)
      x.layout.ranks.flatten (x.layout.points.filter (· != p)) (shortened x.layout z.cell) := by
  intro q hq
  by_cases eq : q = p
  · subst q
    refine ⟨_, Finmap.lookup_insert _, ?_⟩
    simp [markRow]
  have ne : x.dir.tkAddr (u.book.tag q) ≠ x.dir.tkAddr (u.book.tag p) :=
    fun e => eq (ticket_injective ok.book hq (ok.scan_named (List.of_mem_zip sel.pair).1).2 e)
  obtain ⟨r, rd, old⟩ := ok.primary.marks q hq
  refine ⟨_, (Finmap.lookup_insert_of_ne _ ne).trans rd, ?_⟩
  simp only [Finset.mem_erase, and_iff_right eq]
  split
  next live =>
    rw [ite_eq_left live] at old
    obtain ⟨w, hw, alive, handle, slot, k, mem, ptr⟩ := old
    exact ⟨w, hw, alive, handle, slot, k, zip_survivor ok.primary.nodup ok.old_scan.1 sel.pair mem eq, ptr⟩
  next outside => rwa [ite_eq_right outside] at old

theorem Selected.no_strays (_sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    NoStrays (ticketDir u.book x.dir.tkAddr) z.cleaned (x.layout.points.filter (· != p)) := by
  intro i row rd miss
  by_cases eq : i = x.dir.tkAddr (u.book.tag p)
  · subst i
    rw [Site.cleaned, Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    simp [ClearMark, markRow]
  rw [Site.cleaned, Finmap.lookup_insert_of_ne _ eq] at rd
  rcases ok.ticket_cases rd with clear | ⟨q, hq, name, _⟩
  · exact clear
  · have ne : q ≠ p := fun e => eq (e ▸ name)
    exact (miss (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, bne_iff_ne.mpr ne⟩, name.symm⟩)).elim

theorem Selected.survivors (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    (x.layout.points.filter (· != p)).toFinset = u.data.frame.epoch.lines.erase p := by
  have _ := sel.mem
  rw [← ok.primary.live]
  ext q
  simp [and_comm]

end DCH.Unified.Bootstrap.Functor

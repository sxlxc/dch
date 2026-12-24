module

public import DCH.Unified.Bootstrap.Functor.PublishRows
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


def backIndex (anchor : ℕ) : Word → ℕ
  | .ptr i => i
  | _ => anchor

theorem Reserved.back {ticket} {site : AddSite m ts ticket} (res : Reserved s site)
    {i : ℕ} {r} (ne : i ≠ site.header) (read : m.lookup i = some r) :
    (bookRows s site).lookup i = some
      (if i = backIndex site.anchor (site.row 0) then Function.update r 2 (.ptr (cellAddr J s)) else r) := by
  have dg : i ≠ scratchAddr J s := fun e => res.dest (e ▸ Finmap.mem_of_lookup_eq_some read)
  have cg : i ≠ cellAddr J s := fun e => res.cell (e ▸ Finmap.mem_of_lookup_eq_some read)
  have old : (putField ((m.insert (scratchAddr J s) (fun _ => .nil)).insert (cellAddr J s)
      (pairRow (.ptr ticket, site.row 0) .nil)) site.header 0 (.ptr (cellAddr J s))).lookup i = some r := by
    rw [putField_other ne, Finmap.lookup_insert_of_ne _ cg, Finmap.lookup_insert_of_ne _ dg, read]
  unfold bookRows reserved linked backRows
  rcases site.next with nil | ⟨k, _, ptr⟩
  · rw [nil] at old ⊢
    simp only [ite_true, updateNeighbor, backIndex]
    have hit := (putField_other (m := _) ne 1 (.ptr (cellAddr J s))).trans old
    by_cases eq : i = site.anchor <;> simp only [eq, ↓reduceIte]
    · subst i; exact putField_read hit _ _
    · rw [putField_other eq, hit]
  · rw [ptr] at old ⊢
    simp only [reduceCtorEq, ite_false, updateNeighbor, backIndex]
    by_cases eq : i = k <;> simp only [eq, ↓reduceIte]
    · subst i; exact putField_read old _ _
    · rw [putField_other eq, old]

theorem Located.scan (loc : Located u x p dir site) (ok : Valid J cp u x amount) :
    ScanChain (ticketDir (u.book.intern p).ret dir.tkAddr) x.layout.metadata .nil (site.row 0)
      (site.row 1) x.layout.points x.layout.scan →
    site.row 0 = Arena.front x.layout.scan .nil ∧ site.row 1 = Arena.front x.layout.scan.reverse .nil ∧
    site.row 4 = .nil := by
  intro path
  obtain ⟨_, read, _, free, _⟩ := ok.primary.path
  have rd := site.read
  rw [loc.header] at rd
  obtain rfl := Option.some.inj (read.symm.trans rd)
  rw [ok.shape.free] at free
  exact ⟨path.info.1, path.info.2.1, free⟩

theorem Issued.chain (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) :
    ScanChain (ticketDir (u.book.intern p).ret dir.tkAddr) x.layout.metadata .nil (site.row 0)
      (site.row 1) x.layout.points x.layout.scan := by
  obtain ⟨_, rep⟩ := iss.primary
  obtain ⟨w, read, _, _, path⟩ := rep.path
  have rd := site.read
  rw [loc.header] at rd
  change x.layout.metadata.lookup x.layout.header = some w at read
  obtain rfl := Option.some.inj (read.symm.trans rd)
  exact scan_chain path

theorem Located.backIndex_eq (loc : Located u x p dir site) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) :
    Arena.front x.layout.spine.reverse .nil = .ptr (backIndex site.anchor (site.row 0)) ∧
    site.header ≠ backIndex site.anchor (site.row 0) := by
  have shape : x.layout.spine = x.layout.beforeScan ++ x.layout.scan.reverse := by
    simp [Layout.spine, Layout.beforeScan]
  have before : Arena.front x.layout.beforeScan.reverse .nil = .ptr x.layout.anchor := by
    rw [Arena.front, List.head?_reverse, List.getLast?_eq_some_getLast (by simp [Layout.beforeScan])]; rfl
  have eq : Arena.front x.layout.spine.reverse .nil = .ptr (backIndex site.anchor (site.row 0)) := by
    rw [shape, List.reverse_append, List.reverse_reverse, Arena.front_append, before,
      (loc.scan ok (iss.chain loc)).1, loc.anchor]
    cases x.layout.scan <;> rfl
  have nd := ok.primary.unique
  have tail : x.layout.spine.tail ≠ [] := by
    intro nil
    have len := congrArg List.length nil
    simp [Layout.spine, ok.primary.count, rankCapacity] at len
  have mem : backIndex site.anchor (site.row 0) ∈ x.layout.spine.tail := by
    have h : x.layout.spine = x.layout.header :: x.layout.spine.tail := rfl
    generalize x.layout.spine.tail = xs at h tail ⊢
    rw [h, List.reverse_cons, Arena.front_append] at eq
    apply List.mem_reverse.mp
    have pos := List.reverse_ne_nil_iff.mpr tail
    generalize xs.reverse = ys at eq pos ⊢
    cases ys with
    | nil => contradiction
    | cons => exact Arena.front_mem (show _ = Arena.front _ .nil from (Word.ptr.inj eq).symm ▸ rfl)
  exact ⟨eq, fun e => (List.nodup_cons.mp nd).1 (loc.header ▸ e.symm ▸ mem)⟩

end DCH.Unified.Bootstrap.Functor

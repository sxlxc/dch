module

public import DCH.Unified.Bootstrap.Functor.PublishTidy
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



theorem anchor_eq (l : Layout j) :
    Word.ptr l.anchor = Arena.front l.beforeScan.reverse .nil := by
  rw [Arena.front, List.head?_reverse, List.getLast?_eq_some_getLast (by simp [Layout.beforeScan])]
  rfl

theorem FinalCarry.anchor (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (clean : Rows 12) : y.reg (ctl J 2) = .ptr (posted m part v clean).anchor := by
  have addr : v.addr = scratchAddr J a.v := ins.address
  have eq := congrArg List.flatten (cut_ranks x.layout.ranks)
  rw [List.flatten_append] at eq
  rw [ins.anchor, final.active, AddSite.controls, loc.anchor, anchor_eq, anchor_eq]
  simp only [Layout.beforeScan, posted, published_flatten, eq, ok.shape.free, List.append_nil,
    List.map_append, List.map_cons, addr, List.reverse_cons, List.reverse_append, Arena.front_append]
  generalize (pending x.layout.ranks).flatten = vs
  cases vs with
  | nil => rfl
  | cons z zs =>
    simp only [firstSlot, List.map_cons, List.reverse_cons, Arena.front_append]
    rfl

theorem FinalCarry.mass (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs) :
    ((published x.layout v).flatten.map Slot.weight).sum = e.after.epoch.count := by
  have weight := ins.aligned.2.1
  rw [ins.route] at weight
  have eq := weight.trans final.arrival.trace.result.2
  have old := ok.primary.weight
  rw [cut_ranks x.layout.ranks, List.flatten_append, List.map_append, List.sum_append] at old
  rw [published_flatten, List.map_cons, List.sum_cons, eq, sum_mass, e.count, ← old]
  omega

theorem FinalCarry.path (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (fresh : p ∉ u.data.live) :
    ∃ clean, LivePath12 (ticketDir (u.book.intern p).ret dir.tkAddr) (publishedRows m part v)
      part.markedRows .nil (.ptr (cellAddr J a.v))
      (if site.row 0 = .nil then .ptr (cellAddr J a.v) else site.row 1)
      (p :: x.layout.points) (cellAddr J a.v :: x.layout.scan) clean ∧ BlankMarks clean := by
  have known : ∀ q ∈ p :: x.layout.points, q ∈ (u.book.intern p).ret.domain := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact (u.book.intern_ok q).2.1
    · exact (u.book.intern_ok p).1.old (ok.scan_named h).2
  exact (final.marks ok iss loc fresh ins).realize (planned_book iss.book part.plan).1 known
    (by rw [List.toFinset_cons, ok.primary.live, e.geometry])
    (List.nodup_cons.mpr ⟨fun h => fresh (ok.scan_named h).1, ok.primary.nodup⟩)
    (final.scan ok iss loc v) (FinalCarry.no_strays part ok iss loc)

end DCH.Unified.Bootstrap.Functor

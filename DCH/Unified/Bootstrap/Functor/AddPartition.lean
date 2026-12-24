module

public import DCH.Unified.Bootstrap.Functor.Landing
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


open Tournament

def pendingRows (l : Layout j) := pieces (pending l.ranks).flatten

theorem landed (st : CarryState a site (consumed x.layout.ranks) [] site.ids [] q m)
    (ok : Valid J cp u x amount) (loc : Located u x p dir site) :
    ∃ land : Landing (site.controls (scratchAddr J a.v)) q (x.rest ∪ f),
      land.residual = m ∪ pendingRows x.layout ∧
      land.active = firstSlot (pending x.layout.ranks).flatten := by
  obtain ⟨n, short, ne, ⟨target⟩⟩ := st.destination ok loc
  have apart : RankHeap (pendingRows x.layout) m x.rest f := st.apart
  have sep := rows_disjoint_union_right.mp apart.slots
  have eq : q.rest = (m ∪ pendingRows x.layout) ∪ (x.rest ∪ f) := by
    rw [rows_union_comm (rows_disjoint_comm sep.1), rows_union_assoc]
    exact st.heap
  have whole : Target (m ∪ pendingRows x.layout) site.header site.stop site.last (scratchAddr J a.v)
      (firstSlot (pending x.layout.ranks).flatten) n := by
    have lift (i r) (rd : m.lookup i = some r) : (m ∪ pendingRows x.layout).lookup i = some r := by
      rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
    exact ⟨_, _, lift _ _ target.head, lift _ _ target.found, Finmap.mem_union.mpr (.inl target.endMem),
      lift _ _ target.vacant, target.hi, target.hd, target.id, target.path.frame _⟩
  exact ⟨⟨_, _, n, whole, ne, eq, rows_disjoint_union_left.mpr ⟨apart.md, sep.2⟩, short⟩, rfl, rfl⟩

variable {e : u.data.frame.Addition p}

structure FinalCarry
    (a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
      (x.layout.owned ∪ (x.rest ∪ f)) s)
    (site : AddSite x.layout.metadata ts (newAddr u dir p))
    (e : u.data.frame.Addition p)
    (part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a) (m : Rows 12) : Prop where
  state : CarryState a site (consumed x.layout.ranks) [] site.ids []
    (payloadAfter (a.start J site) part.levels) m
  arrival : Arrival e x.layout.ranks part.target.route
  residual : part.target.residual = m ∪ pendingRows x.layout
  active : part.target.active = firstSlot (pending x.layout.ranks).flatten

theorem Issued.partition (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (fresh : p ∉ u.data.live)
    (rf : x.rest.Disjoint f) (ofr : x.layout.owned.Disjoint (x.rest ∪ f))
    (e : u.data.frame.Addition p)
    (a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
      (x.layout.owned ∪ (x.rest ∪ f)) s) :
    ∃ part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a,
      ∃ m, FinalCarry a site e part m := by
  obtain ⟨r, arr⟩ := derive_arrival e fresh ok.primary.matchesFrame ok.primary.routes ok.primary.schedule.2
  obtain ⟨out, plan⟩ := iss.planned ok fresh loc a
  have start := carry_start (a := a) ok loc rf ofr
  obtain ⟨ls, m, cuts, names, events, last⟩ := start.cuts ok iss loc plan fresh r arr.trace.length
  obtain ⟨land, end_, active⟩ := landed last ok loc
  obtain ⟨part, _, route, residual, head, eq⟩ :=
    partition_of_cuts ok ok.shape e arr iss.book plan cuts names events land
  exact ⟨part, m, eq.symm ▸ last, route.symm ▸ arr, residual.trans end_, head.trans active⟩

end DCH.Unified.Bootstrap.Functor

module

public import DCH.Unified.Bootstrap.Functor.BucketSpan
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



def posted (m : Rows 12)
    (part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a)
    (v : Slot j) (clean : Rows 12) : Layout j :=
  ⟨publishedRows m part v, v.chunkRows ∪ (v.blockRows ∪ pendingRows x.layout), x.layout.header,
    x.layout.buckets, published x.layout v, [], p :: x.layout.points, cellAddr J a.v :: x.layout.scan, clean⟩

theorem posted_spine (clean : Rows 12) :
    (posted m part v clean).spine = (x.layout.header :: x.layout.buckets) ++
      v.addr :: (remaining x.layout ++ [cellAddr J a.v]) := by
  simp [posted, Layout.spine, published_flatten, remaining, ids_eq]

theorem FinalCarry.entry_next (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) (v : Slot j) :
    entryImage a site part v 2 = Arena.front (remaining x.layout ++ [cellAddr J a.v]) .nil := by
  obtain ⟨w, read, _, h1, _⟩ := (seed_reservation a site).head (loc.backIndex_eq ok iss).2
  have rd := final.read_control (i := site.header) (by simp [controls, loc.header])
  rw [clearedAt, ite_eq_right (loc.control ok).2.2.2.1, read] at rd
  have old : part.target.residual.lookup site.header = some w := by
    rw [final.residual, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have heq := Option.some.inj (old.symm.trans part.target.target.head)
  have last := (final.scan ok iss loc v).info.2.1
  rw [List.reverse_cons] at last
  change (if part.target.active = .nil then part.target.target.hdr 1 else part.target.active) = _
  rw [← heq, final.active, h1, last, remaining, List.append_assoc, ids_eq]
  cases (pending x.layout.ranks).flatten <;> rfl

theorem FinalCarry.spine (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (clean : Rows 12) : Arena.SpineAt 2 (publishedRows m part v) (posted m part v clean).spine := by
  rw [posted_spine, ← span_nil, span_append]
  have addr : v.addr = scratchAddr J a.v := ins.address
  rw [addr]
  refine ⟨⟨?_, final.bucket_span ok loc v⟩, ⟨_, final.entry v, final.entry_next ok iss loc v⟩,
    final.end_span ok iss loc v⟩
  obtain ⟨_, read, _, _, next, _⟩ := final.head ok iss loc v
  obtain ⟨r, rd, ptr⟩ := ok.primary.spine.1
  have old := site.read
  rw [loc.header] at old
  obtain rfl := Option.some.inj (rd.symm.trans old)
  refine ⟨_, read, next.trans (ptr.trans ?_)⟩
  obtain ⟨stop, _⟩ := loc.control ok
  generalize x.layout.buckets = bs at stop ⊢
  cases bs with
  | nil => contradiction
  | cons => rfl

theorem FinalCarry.footprint (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (clean : Rows 12) :
    (publishedRows m part v).keys = (posted m part v clean).spine.toFinset := by
  have addr : v.addr = scratchAddr J a.v := ins.address
  rw [(final.rows ok loc v).2.2, final.state.keys, posted_spine, addr]
  ext i
  simp [region, suffixKeys, stationary, controls, remaining, targetGroups, or_assoc, or_comm, or_left_comm]

end DCH.Unified.Bootstrap.Functor

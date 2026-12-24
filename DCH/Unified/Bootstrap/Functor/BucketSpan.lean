module

public import DCH.Unified.Bootstrap.Functor.PublishTable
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



theorem Span.nil_last {xs : List ℕ} {w : Word} {i r}
    (h : Span m w xs) (mem : i ∈ xs) (rd : m.lookup i = some r)
    (nil : r 2 = .nil) : Arena.front xs.reverse .nil = .ptr i := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rcases List.mem_cons.mp mem with rfl | hi
    · obtain ⟨row, read, link⟩ := h.1
      obtain rfl := Option.some.inj (read.symm.trans rd)
      cases xs with
      | nil => rfl
      | cons => simp [Arena.front, nil] at link
    · rw [List.reverse_cons, Arena.front_append]
      have first := ih h.2 hi
      generalize xs.reverse = ys at first ⊢
      cases ys with
      | nil => contradiction
      | cons => exact first

theorem FinalCarry.bucket_span (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (v : Slot j) :
    Span (publishedRows m part v) (.ptr (scratchAddr J a.v)) x.layout.buckets := by
  obtain ⟨_, _, _, _, _, nd, last⟩ := loc.control ok
  have path := span_nil.mpr ok.primary.spine
  simp only [Layout.spine, List.append_assoc] at path
  have old := (span_append.mp path.2).1
  apply old.patch nd last
  intro i hi r rd
  obtain ⟨_, _, _, post, _, _, _, _, back, end_, _⟩ := final.bucket ok loc v hi rd
  refine ⟨_, post, ?_⟩
  by_cases ne : r 2 = .nil
  · have eq := Word.ptr.inj ((old.nil_last hi rd ne).symm.trans last)
    rw [ite_eq_left eq]; exact end_ eq
  · exact back ne

theorem Located.reserved_span (loc : Located u x p dir site) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (res : Reserved s site) :
    Span (bookRows s site) (.ptr (cellAddr J s)) x.layout.spine := by
  obtain ⟨last, ne⟩ := loc.backIndex_eq ok iss
  apply (span_nil.mpr ok.primary.spine).patch ok.primary.unique last
  intro i hi r rd
  by_cases eq : i = site.header
  · subst i
    obtain rfl := Option.some.inj (rd.symm.trans site.read)
    obtain ⟨w, read, _, _, keep⟩ := res.head ne
    exact ⟨_, read, by rw [ite_eq_right ne]; exact keep 2 (by decide)⟩
  · refine ⟨_, res.back eq rd, ?_⟩
    split <;> rfl

def remaining (l : Layout j) := ids (pending l.ranks).flatten ++ l.scan.reverse

theorem Valid.cut_spine (ok : Valid J cp u x amount) :
    x.layout.spine = (x.layout.header :: x.layout.buckets ++ ids (consumed x.layout.ranks).flatten) ++
      remaining x.layout := by
  have eq := congrArg List.flatten (cut_ranks x.layout.ranks)
  rw [List.flatten_append] at eq
  simp only [Layout.spine, remaining, ids_eq, ok.shape.free, List.append_nil, eq,
    List.map_append, List.append_assoc, List.cons_append]

theorem FinalCarry.end_span (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) (v : Slot j) :
    Span (publishedRows m part v) .nil (remaining x.layout ++ [cellAddr J a.v]) := by
  have res := seed_reservation a site
  have path := loc.reserved_span ok iss res
  rw [ok.cut_spine] at path
  rw [span_append]
  refine ⟨(span_append.mp path).2.move ?_, ⟨_, (final.tail ok loc (by simp [region, suffixKeys,
    stationary]) res.apart v).trans res.scan, rfl⟩, trivial⟩
  intro i hi r rd
  have mem : i ∈ region x.layout a.v [] := by
    simp only [remaining, List.mem_append, List.mem_reverse] at hi
    simp [region, suffixKeys, targetGroups, stationary]; tauto
  have ne : i ≠ scratchAddr J a.v := by
    intro eq
    apply res.dest
    rw [← Finmap.mem_keys, ok.primary.keys, ok.cut_spine, List.mem_toFinset, ← eq]
    exact List.mem_append_right _ hi
  exact ⟨_, (final.tail ok loc mem ne v).trans rd, rfl⟩

end DCH.Unified.Bootstrap.Functor

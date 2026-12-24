module

public import DCH.Unified.Bootstrap.Functor.BucketWalk
public import DCH.Unified.Bootstrap.Functor.Planned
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


variable {m : Rows 12} {rs gs : List (List (Slot j))} {k i stop size : ℕ} {bs tail xs : List ℕ}

theorem bucket_cut (h : Levels m k (gs ++ rs) bs)
    (path : Arena.SpineAt 2 m (bs ++ tail)) (first : Arena.front (bs ++ tail) .nil = .ptr i)
    (room : xs.length < bs.length) (rank : RankPrefix m (degree j) i xs stop size)
    (len : xs.length = gs.length) :
    ∃ ys, bs = xs ++ stop :: ys ∧ Levels m (k+xs.length) rs (stop :: ys) ∧
      Arena.SpineAt 2 m ((stop :: ys) ++ tail) ∧ size = (rs.head?.getD []).length + 1 := by
  induction rank generalizing gs k bs with
  | finish rd count small =>
    cases gs with
    | cons => simp at len
    | nil =>
      cases bs with
      | nil => simp at room
      | cons a bs =>
        obtain rfl := Word.ptr.inj first
        obtain ⟨r, read, _, n⟩ := h.1
        obtain rfl := Option.some.inj (read.symm.trans rd)
        have eq := Word.scalar.inj (count.symm.trans n)
        exact ⟨bs, rfl, h, path, congrArg Nat.succ (Nat.cast_injective eq)⟩
  | @full a r z is stop size rd _ next rec_ ih =>
    cases gs with
    | nil => simp at len
    | cons v vs =>
      cases bs with
      | nil => simp at room
      | cons b bs =>
        have eq : b = a := Word.ptr.inj first
        subst b
        obtain ⟨⟨w, rw', head⟩, more⟩ := path
        obtain rfl := Option.some.inj (rw'.symm.trans rd)
        obtain ⟨ys, split, levels, spine, count⟩ := ih (gs := vs) (bs := bs) (k := k+1)
          h.2.2 more (head.symm.trans next) (Nat.succ_lt_succ_iff.mp room) (Nat.succ.inj len)
        refine ⟨ys, congrArg (a :: ·) split, ?_, spine, count⟩
        rwa [List.length_cons, show k + (is.length+1) = k+1+is.length by omega]

variable {p : Point} {ts : Rows 12} {dir : TicketState}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}

theorem Located.buckets (loc : Located u x p dir site) (ok : Valid J cp u x amount) :
    ∃ ys, x.layout.buckets = site.ids ++ site.stop :: ys ∧
      Levels x.layout.metadata site.ids.length (pending x.layout.ranks) (site.stop :: ys) ∧
      site.size = ((pending x.layout.ranks).head?.getD []).length + 1 ∧
      ∃ n, Suffix x.layout.metadata site.last site.stop (firstSlot (pending x.layout.ranks).flatten) n ∧
        n ≤ rankCapacity j := by
  have spine := ok.primary.spine
  have nd := ok.primary.unique
  simp only [Layout.spine, List.append_assoc] at spine nd
  obtain ⟨⟨r, rd, front⟩, path⟩ := spine
  have read := site.read
  rw [loc.header] at read
  obtain rfl := Option.some.inj (rd.symm.trans read)
  have fit : site.ids.length < x.layout.buckets.length := by
    rw [loc.count, consumed, List.length_take, ok.primary.count, rankCapacity]
    have := ok.primary.schedule.1
    omega
  have levels := levels_zero ok.primary.table ok.primary.fit
  rw [cut_ranks x.layout.ranks] at levels
  obtain ⟨ys, split, remaining, link, count⟩ := bucket_cut levels path
    (front.symm.trans site.firstPtr) fit loc.prefixPath loc.count
  have distinct := (List.nodup_append.mp (List.nodup_cons.mp nd).2).1
  rw [split] at distinct
  have last : (site.stop :: ys).getLast (by simp) = site.last := by
    have ptr := loc.last
    rw [Image.last, split, List.reverse_append, Arena.front, List.head?_append,
      List.head?_reverse, List.getLast?_eq_some_getLast (by simp)] at ptr
    exact Word.ptr.inj ptr
  obtain ⟨n, walk, le⟩ := bucket_suffix remaining link (List.nodup_append.mp distinct).2.1 last
  have length := ok.primary.count
  rw [split, List.length_append] at length
  exact ⟨ys, split, by simpa using remaining, count, n, walk, by omega⟩

end DCH.Unified.Bootstrap.Functor

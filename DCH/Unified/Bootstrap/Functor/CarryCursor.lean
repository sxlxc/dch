module

public import DCH.Unified.Bootstrap.Functor.CarryPeers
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


variable {vs : List (Slot j)} {ys : List ℕ}

theorem levels_skip {gs rs : List (List (Slot j))} {bs tail : List ℕ} {k : ℕ}
    (h : Levels m k (gs ++ rs) (bs ++ tail)) (len : bs.length = gs.length) :
    Levels m (k+gs.length) rs tail := by
  induction gs generalizing k bs with
  | nil =>
    have no := List.eq_nil_of_length_eq_zero len
    subst bs; exact h
  | cons v gs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      rw [List.length_cons, show k+(gs.length+1) = k+1+gs.length by omega]
      exact ih h.2.2 (Nat.succ.inj len)

theorem rank_full {i g stop size : ℕ}
    (rank : RankPrefix m g i todoIds stop size) (pos : 0 < todoIds.length) :
    ∃ z is r, todoIds = i :: is ∧ m.lookup i = some r ∧ r 2 = .ptr z ∧
      RankPrefix m g z is stop size := by
  cases rank with
  | finish => contradiction
  | full read _ next rec_ => exact ⟨_, _, _, rfl, read, next, rec_⟩

theorem CarryState.cursor (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (ok : Valid J cp u x amount) (loc : Located u x p dir site) :
    ∃ i is r, todoIds = q.cursor :: is ∧
      RankPrefix x.layout.metadata (degree j) i is site.stop site.size ∧
      q.cursor ∈ controls x.layout ∧ q.cursor ∉ used ∧ q.cursor ≠ site.stop ∧
      m.lookup q.cursor = some r ∧ r 2 = .ptr i ∧ r 0 = firstSlot vs ∧
      BucketLinks x.layout.metadata pre.length vs := by
  have count := loc.count
  rw [st.idsEq, st.groups, List.length_append, List.length_append, st.len, List.length_cons] at count
  obtain ⟨i, is, row, eq, read, next, rec_⟩ := rank_full st.rank (by omega)
  let y := q.cursor
  suffices ∃ r, y ∈ controls x.layout ∧ y ∉ used ∧ y ≠ site.stop ∧
      m.lookup y = some r ∧ r 2 = .ptr i ∧ r 0 = firstSlot vs ∧
      BucketLinks x.layout.metadata pre.length vs by
    obtain ⟨r, h⟩ := this
    exact ⟨i, is, r, eq, rec_, h⟩
  · obtain ⟨ys, split, _⟩ := loc.buckets ok
    rw [st.idsEq, eq, List.append_assoc] at split
    have nd := ok.primary.unique
    have levels := levels_zero ok.primary.table ok.primary.fit
    rw [st.ranks, split] at levels
    have rest := levels_skip levels st.len
    rw [zero_add] at rest
    obtain ⟨r, rd, link, _⟩ := rest.1
    obtain rfl := Option.some.inj (read.symm.trans rd)
    have mem : y ∈ x.layout.buckets := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
    have control : y ∈ controls x.layout := List.mem_toFinset.mpr (.tail _ mem)
    simp only [Layout.spine, List.append_assoc, List.nodup_cons, List.nodup_append] at nd
    have distinct := nd.2.1
    rw [split] at distinct
    obtain ⟨_, tail, cross⟩ := List.nodup_append.mp distinct
    have miss : y ∉ used := fun hy => cross y hy y List.mem_cons_self rfl
    have ne : y ≠ site.stop := fun e => (List.nodup_cons.mp tail).1
      (List.mem_append_right _ (e.symm ▸ List.mem_cons_self))
    have nh : y ≠ x.layout.header := fun e => nd.1 (List.mem_append_left _ (e ▸ mem))
    have sub : ∀ i ∈ x.layout.metadata, i ∈ a.v.heap := by
      intro i hi; rw [a.heap]; exact Finmap.mem_union.mpr (.inl hi)
    obtain ⟨w, hit, _, keep, back⟩ := loc.keep ok sub y _ read
    refine ⟨w, control, miss, ne, ?_, (back (by rw [next]; simp)).trans next,
      (keep nh).1.trans link, rest.2.1⟩
    rw [st.rows y (by rw [st.keys]; exact Finset.mem_union_right _ control), clearedAt,
      ite_eq_right miss]
    exact hit

end DCH.Unified.Bootstrap.Functor

module

public import DCH.Unified.Bootstrap.Functor.CarryAdvance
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


variable {vs : List (Slot j)}

theorem CarryState.step (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (ok : Valid J cp u x amount) (iss : Issued J u x p ts dir t)
    (loc : Located u x p dir site) (plan : Planned J a site out)
    (fresh : p ∉ u.data.live) (r : Tournament.Route (epochHeight j)) (event : Promotion) :
    ∃ l : Tier j, ∃ is m', l.peers = vs ∧ l.event = event ∧ q.cursor ≠ site.stop ∧
      Nonempty (TierSplit J (u.book.intern p).ret dir.tkAddr out q l) ∧
      CarryState a site (pre ++ [vs]) todo (used ++ [q.cursor]) is (l.after q) m' := by
  obtain ⟨i, is, row, curr, rank, mem, miss, ne, rd, next, link, bucket⟩ := st.cursor ok loc
  obtain ⟨cells, kept, hdr, part⟩ := st.split ok
  obtain ⟨heap, rows, post⟩ := st.advance ok part mem miss rd curr rank r event
  let m' := kept ∪ hdr.insert q.cursor (clearBucket row)
  let A := pieces (targetGroups x.layout todo).flatten
  let l : Tier j := ⟨vs, r, i, rankRows A m' x.rest f, 0, event⟩
  have read := (part.third.same _ mem).trans rd
  refine ⟨l, is, m', rfl, rfl, ne, ⟨⟨hdr ∪ f, keptRows A kept x.rest, cells, row,
    ?_, next, link, heap, rows, st.slotPart ok loc iss plan bucket part.first,
    st.apart_live ok fresh, ?_⟩⟩, post⟩
  · rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read), read]
  · exact post.closed ok iss loc plan part.second.footprint (fun i hi => (Finmap.lookup_union_left
      (Finmap.mem_keys.mp hi)).symm)

theorem rank_stop {i g stop size : ℕ} (rank : RankPrefix m g i [] stop size) : i = stop := by
  cases rank; rfl

theorem CarryState.cuts (st : CarryState a site pre todo used todoIds q m)
    (ok : Valid J cp u x amount) (iss : Issued J u x p ts dir t)
    (loc : Located u x p dir site) (plan : Planned J a site out)
    (fresh : p ∉ u.data.live) (r : Tournament.Route (epochHeight j))
    {events : List Promotion} (len : events.length = todo.length) :
    ∃ ls : List (Tier j), ∃ finalRows,
      Cuts J (u.book.intern p).ret dir.tkAddr out (site.controls (scratchAddr J a.v)) q ls ∧
      ls.map Tier.peers = todo ∧ ls.map Tier.event = events ∧
      CarryState a site (consumed x.layout.ranks) [] site.ids [] (payloadAfter q ls) finalRows := by
  induction todo generalizing pre used todoIds q m events with
  | nil =>
    have eq := loc.count
    rw [st.idsEq, st.groups, List.append_nil, List.length_append, st.len] at eq
    have nil : todoIds = [] := List.eq_nil_of_length_eq_zero (by omega)
    have preEq := st.groups
    have usedEq := st.idsEq
    rw [List.append_nil] at preEq
    rw [nil, List.append_nil] at usedEq
    have no := List.eq_nil_of_length_eq_zero len
    subst todoIds events pre used
    exact ⟨[], m, .stop (rank_stop st.rank), rfl, rfl, st⟩
  | cons vs todo ih =>
    cases events with
    | nil => simp at len
    | cons e es =>
      obtain ⟨l, is, m', peer, event, ne, ⟨part⟩, post⟩ := st.step ok iss loc plan fresh r e
      obtain ⟨ls, last, cuts, peers, events, final⟩ := ih post (Nat.succ.inj len)
      exact ⟨l :: ls, last, .step ne part cuts, by rw [List.map_cons, peer, peers],
        by rw [List.map_cons, event, events], final⟩

theorem PromotionLog.length {L n chunks zs after count result}
    (log : PromotionLog j L n chunks todo zs after count result) : zs.length = todo.length := by
  induction log with
  | stop => rfl
  | next _ _ _ _ ih => exact congrArg Nat.succ ih

end DCH.Unified.Bootstrap.Functor

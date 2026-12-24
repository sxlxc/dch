module

public import DCH.Unified.Bootstrap.Functor.MarkSet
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


variable {vs : List (Slot j)} {pt : Point} {ls : List (Tier j)}

theorem queue_binding (sep : vs.Pairwise (fun a b => Disjoint a.live b.live)) (mem : v ∈ vs)
    (live : pt ∈ v.live) : queueHandleAt (vs.map Slot.operand) pt = some (v.handle pt) := by
  induction vs with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨apart, pair⟩ := List.pairwise_cons.mp sep
    rw [List.map_cons, queueHandleAt]
    rcases List.mem_cons.mp mem with rfl | h
    · exact ite_eq_left live
    · exact (ite_eq_right (Finset.disjoint_right.mp (apart v h) live)).trans (ih pair h)

theorem moved_binding (sep : (ls.map Tier.peers).flatten.Pairwise (fun a b => Disjoint a.live b.live))
    (mem : v ∈ (ls.map Tier.peers).flatten) (live : pt ∈ v.live) (fresh : pt ∉ q.live) :
    (payloadAfter q ls).binding pt = some (v.handle pt) := by
  induction ls generalizing q with
  | nil => contradiction
  | cons l ls ih =>
    rw [List.map_cons, List.flatten_cons] at mem sep
    obtain ⟨front, tail, cross⟩ := List.pairwise_append.mp sep
    rcases List.mem_append.mp mem with h | h
    · have eq : rankLive [l.peers] = queueLive (l.peers.map Slot.operand) := by simp [rankLive]
      have hit : pt ∈ (l.after q).live :=
        Finset.mem_union_right _ (eq ▸ (show pt ∈ rankLive [l.peers] by
          rw [rankLive_mem]; exact ⟨v, by simpa using h, live⟩))
      rw [payloadAfter, (payloadAfter_binding _ ls hit).2]
      exact (ite_eq_right fresh).trans (queue_binding front h live)
    · refine ih tail h ?_
      intro hit
      have old : pt ∈ rankLive [l.peers] := by
        simpa [rankLive] using (Finset.mem_union.mp hit).resolve_left fresh
      obtain ⟨w, hw, own⟩ := rankLive_mem.mp old
      exact Finset.disjoint_left.mp (cross w (by simpa using hw) v h) own live

theorem FinalCarry.binding (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (fresh : p ∉ u.data.live) {w : Slot j} (mem : w ∈ (consumed x.layout.ranks).flatten)
    (live : pt ∈ w.live)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs) :
    pt ∈ v.live ∧ v.handle pt = w.handle pt := by
  have sep := ok.slots_apart
  rw [cut_ranks x.layout.ranks, List.flatten_append, List.pairwise_append] at sep
  have pre : pt ∈ rankLive (consumed x.layout.ranks) := rankLive_mem.mpr ⟨w, mem, live⟩
  have old : pt ∈ u.data.live := by
    rw [ok.lines, cut_ranks x.layout.ranks, rank_append]; exact Finset.mem_union_left _ pre
  have after : pt ∈ v.live := by
    rw [ins.aligned.1, ins.route, final.arrival.trace.result.1]
    exact Finset.mem_union_right _ pre
  have miss : pt ∉ (a.start J site).live := by
    change pt ∉ ({p} : Finset Point)
    exact fun h => fresh (Finset.mem_singleton.mp h ▸ old)
  exact ⟨after, Option.some.inj ((ins.binding pt after).symm.trans
    (moved_binding (ls := part.levels) (v := w) (by rw [part.peers]; exact sep.1)
      (by rw [part.peers]; exact mem) live miss))⟩

end DCH.Unified.Bootstrap.Functor

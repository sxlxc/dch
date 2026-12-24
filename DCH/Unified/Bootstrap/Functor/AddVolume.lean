module

public import DCH.Unified.Bootstrap.Functor.EraseUpdate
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

open Outer Outer.Catalog
variable {idx : Address} {cell : Cell (epochHeight j)} {e : u.data.frame.Erasure idx cell}
  {site : Site v cell.line (x.dir.tkAddr (u.book.tag cell.line)) x.layout.metadata x.tickets}
open IntervalTree Sentinels.Symbolic ChainTree PrimaryCallList FunctorEpoch


theorem birth_volume (j base : ℕ) (b : TicketBook) (gone : List ℕ) (lines : Finset Point) :
    callArcs (birthCall b gone (Outer.Catalog.build base (rankBudget j) (UpperChain lines)).ret) ≤
      lines.card := by
  obtain ⟨rep, eq, _⟩ := Outer.Catalog.build_ok base (rankBudget j) lines
    (Nat.add_pos_left (by decide) _) _ rfl
  rw [birthCall, callArcs, report_volume, ← eq]
  exact (congrArg List.length (show (sequence _).flatMap Piece.points = UpperChain lines from rep.1)).le.trans
    (chain_size _)

theorem PromotionLog.volume {L n chunks gs zs after count out} (log : PromotionLog j L n chunks gs zs after count out)
    (b : TicketBook) (deg : 2 ≤ degree j) (live : L.card ≤ n)
    (bound : ∀ v ∈ gs.flatten, v.live.card ≤ v.weight)
    (full : ∀ vs ∈ gs, vs.length + 1 = degree j) {rs} (uniform : Uniform j n (gs ++ rs)) :
    runArcs (zs.map (fun a => birthCall b (Maintenance.retiredHandles b.tag a) a.issued)) ≤
      2 * (gs.map scanMass).sum := by
  induction log with
  | stop => simp [runArcs]
  | @next L n chunks vs groups z zs after count out base _ issued _ ih =>
    have vsFull := full _ List.mem_cons_self
    have mass : n + scanMass vs = n * degree j := rank_mass uniform vsFull
    have min := Nat.mul_le_mul_left n deg
    have tail : Uniform j (n + scanMass vs) (groups ++ rs) := by rw [mass]; exact uniform.2
    have cap := rankLive_bound [vs] (by
      intro v hv; exact bound v (List.mem_append_left _ (by simpa using hv)))
    change (queueLive ((vs ++ []).map Slot.operand)).card ≤ scanMass vs + 0 at cap
    rw [List.append_nil] at cap
    have le : (L ∪ queueLive (vs.map Slot.operand)).card ≤ n + scanMass vs :=
      (Finset.card_union_le ..).trans (Nat.add_le_add live (by omega))
    have hd := birth_volume j base b (Maintenance.retiredHandles b.tag z)
      (L ∪ queueLive (vs.map Slot.operand))
    rw [issued] at hd
    have rest := ih le (fun a ha => bound _ (List.mem_append_right _ ha))
      (fun a ha => full _ (.tail _ ha)) tail
    simp only [runArcs, List.map_cons, List.sum_cons] at rest ⊢
    omega

theorem add_volume (ok : Valid J cp u x amount) (big : 256 ≤ j)
    (room : u.data.count + 1 ≤ 2 ^ (j+1)) (fresh : p ∉ u.data.live) :
    let b := (u.book.intern p).ret
    runArcs ((addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh).map
      (RecordKeys.Call.named b.tag)) ≤ 1 + 2 * u.data.count := by
  intro b
  let e := u.data.frame.add p big room fresh
  obtain ⟨_, arr⟩ := derive_arrival e fresh ok.primary.matchesFrame ok.primary.routes ok.primary.schedule.2
  have unif := ok.shape.weight
  have mass := ok.primary.weight
  rw [cut_ranks x.layout.ranks] at unif mass
  rw [List.flatten_append, List.map_append, List.sum_append] at mass
  have bound : ∀ v ∈ (consumed x.layout.ranks).flatten, v.live.card ≤ v.weight := by
    intro v hv
    have mem : v ∈ x.layout.ranks.flatten := by
      rw [cut_ranks x.layout.ranks, List.flatten_append]; exact List.mem_append_left _ hv
    have st := (ok.primary.slots.focus mem).1.1
    exact (Finset.card_le_card (J.live_sub_hist st)).trans (J.hist_le_weight st)
  have vol := arr.trace.volume b (Nat.pow_le_pow_right (by decide : 0 < 2) (epoch_scales big).1)
    (by simp) bound (cut_plan _ ok.primary.schedule.2).2.2.2.2 unif
  rw [sum_mass] at vol
  have first := birth_volume j u.data.frame.fresh b [] {p}
  rw [BlockState.singleton_chain, Finset.card_singleton] at first
  change runArcs ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ≤ 1 + 2 * u.data.frame.epoch.count
  rw [addition_journal_eq]
  simp only [runArcs, List.map_cons, List.sum_cons] at vol ⊢
  omega

end DCH.Unified.Bootstrap.Functor

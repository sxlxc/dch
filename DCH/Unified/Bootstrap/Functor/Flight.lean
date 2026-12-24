module

public import DCH.Unified.Bootstrap.Functor.Slice
import Mathlib.Tactic

/-! Match the physical bucket cuts against the promotion log. Only the
logical chunk allocator chooses the base index of a birth. -/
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

inductive Cuts (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12)
    (d : Controls) : Payload j → List (Tier j) → Prop where
  | stop {q : Payload j} (end_ : q.cursor = d.stop) : Cuts J b tk ts d q []
  | step {q : Payload j} {l : Tier j} {ls : List (Tier j)} (more : q.cursor ≠ d.stop) (part : TierSplit J b tk ts q l)
      (tail : Cuts J b tk ts d (l.after q) ls) : Cuts J b tk ts d q (l :: ls)

theorem issued_chunks {L : Finset Point} {base : ℕ} {event : Promotion}
    (eq : (Outer.Catalog.build base (rankBudget j) (UpperChain L)).ret = event.issued) :
    (content event.issued.tree).flatten = UpperChain L := by
  rw [← eq]
  exact (build_ok _ _ _ (Nat.add_pos_left (by decide) _) _ rfl).1.1

theorem certify_flight {ls : List (Tier j)} {L n chunks}
    (book : TicketRep12 ts b rt cnt pow hd dir)
    (cuts : Cuts J b dir.tkAddr ts d q ls)
    (log : PromotionLog j q.live q.weight q.chunks (ls.map Tier.peers) (ls.map Tier.event) L n chunks)
    (big : 256 ≤ j)
    (uniform : Uniform j q.weight (ls.map Tier.peers))
    (full : ∀ vs ∈ ls.map Tier.peers, vs.length + 1 = degree j)
    (pos : 0 < q.weight) (cap : n ≤ 2^(j+1)) (contentEq : q.chunks.flatten = UpperChain q.live) :
    ∃ levels : List (Tier j), levels.map Tier.peers = ls.map Tier.peers ∧
      levels.map Tier.event = ls.map Tier.event ∧
      CarryReady J b dir.tkAddr ts d q levels ∧ payloadAfter q levels = payloadAfter q ls ∧
      (payloadAfter q ls).live = L ∧ (payloadAfter q ls).weight = n ∧ (payloadAfter q ls).chunks = chunks := by
  induction cuts with
  | stop stop =>
    cases log
    exact ⟨[], rfl, rfl, stop, rfl, rfl, rfl, rfl⟩
  | @step q l ls more part tail ih =>
    cases log with
    | next base align issued trail =>
      have count := full l.peers List.mem_cons_self
      have size : (l.after q).weight = q.weight * degree j := rank_mass uniform count
      have unif : Uniform j (l.after q).weight (ls.map Tier.peers) := size.symm ▸ uniform.2
      have positive : 0 < (l.after q).weight := Nat.add_pos_left pos _
      have bigger : q.weight ≤ scanMass l.peers := by
        have deg : 2 ≤ degree j := Nat.pow_le_pow_right (by decide : 0 < 2) (epoch_scales big).1
        have mult := Nat.mul_le_mul_left q.weight deg
        change q.weight + scanMass l.peers = _ at size
        omega
      have max : (l.after q).weight ≤ 2^(j+1) := by
        have rem := trail.result.2
        change q.weight + scanMass l.peers ≤ _
        omega
      obtain ⟨levels, peers, events, ok, same, final⟩ :=
        ih trail unif (fun vs h => full vs (.tail _ h)) positive (issued_chunks issued)
      let step := {l with base := base}
      have level : FullRank J b dir.tkAddr ts d q step := by
        refine ⟨more, count, size, bigger, pos, max, align, issued, ?_⟩
        intro u z o c cs hold
        have part' : TierSplit J b dir.tkAddr ts q step :=
          ⟨part.frame, part.other, part.cells, part.row, part.read, part.next, part.link, part.heap,
            part.residual, part.peers, part.apart, part.closed⟩
        exact part'.slice book pos contentEq hold
      exact ⟨step :: levels, congrArg (l.peers :: ·) peers, congrArg (l.event :: ·) events,
        ⟨level, ok⟩, same, final⟩

end DCH.Unified.Bootstrap.Functor

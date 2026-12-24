module

public import DCH.Unified.Bootstrap.Functor.Flight
import Mathlib.Tactic

/-! Assemble the rank carry for an arbitrary singleton allocation.
Final storage addresses stay independent of the logical promotion bases. -/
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

open Kinetic.Tournament

structure Landing (d : Controls) (q : Payload j) (frame : Rows 12) where
  residual : Rows 12
  active : Word
  distance : ℕ
  target : Target residual d.header d.stop d.last d.dest active distance
  distinct : d.last ≠ d.dest
  rest : q.rest = residual ∪ frame
  sep : residual.Disjoint frame
  short : distance ≤ rankCapacity j

theorem uniform_prefix {rs tail : List (List (Slot j))} {n : ℕ}
    (h : Uniform j n (rs ++ tail)) : Uniform j n rs := by
  induction rs generalizing n with
  | nil => trivial
  | cons vs rs ih => exact ⟨h.1, ih h.2⟩

theorem planned_book {p : Point} {base : ℕ} {m f out : Rows 12}
    {a : Seed J b dir.tkAddr j base p ts m f s}
    {site : AddSite m ts (dir.tkAddr (b.tag p))}
    (book : TicketRep12 ts b rt cnt pow hd dir) (plan : Planned J a site out) :
    TicketRep12 out b rt cnt pow hd dir ∧ out.keys = ts.keys := by
  have eq : out.keys = ts.keys := by
    rw [plan.move.effects.1, marked, PolyNavAlloc.rows_keys_insert,
      Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some site.lookup)]
  refine ⟨book.updateExtra eq ?_, eq⟩
  rw [plan.move.effects.2.1]
  apply Finmap.ext_lookup
  intro i
  rw [Barrier.projectN_lookup, Barrier.projectN_lookup, marked]
  by_cases e : i = dir.tkAddr (b.tag p)
  · subst i
    rw [Finmap.lookup_insert, site.lookup]
    apply congrArg some
    ext k
    exact markRow_other _ _ _ _ _ (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  · rw [Finmap.lookup_insert_of_ne _ e]

variable {p : Point} {ls : List (Tier j)} {frame out : Rows 12}
    {site : AddSite x.layout.metadata ts (dir.tkAddr (b.tag p))}
    {a : Seed J b dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata (x.layout.owned ∪ frame) s}
    {r : Route (epochHeight j)}

theorem partition_of_cuts (ok : Valid J cp u x amount) (shape : RankShape x.layout)
    (z : u.data.frame.Addition p) (arr : Arrival z x.layout.ranks r)
    (book : TicketRep12 ts b rt cnt pow hd dir) (plan : Planned J a site out)
    (cuts : Cuts J b dir.tkAddr out (site.controls (scratchAddr J a.v)) (a.start J site) ls)
    (peers : ls.map Tier.peers = consumed x.layout.ranks) (events : ls.map Tier.event = z.data.joins)
    (land : Landing (site.controls (scratchAddr J a.v)) (payloadAfter (a.start J site) ls) frame) :
    ∃ part : AddPartition J z site (consumed x.layout.ranks) frame a,
      part.markedRows = out ∧ part.target.route = r ∧ part.target.residual = land.residual ∧
      part.target.active = land.active ∧ payloadAfter (a.start J site) part.levels = payloadAfter (a.start J site) ls := by
  have log := arr.trace
  rw [← peers, ← events] at log
  have unif := shape.weight
  rw [cut_ranks x.layout.ranks] at unif
  have full := (cut_plan x.layout.ranks ok.primary.schedule.2).2.2.2.2
  have vol := ok.primary.volume J (cut_ranks x.layout.ranks)
  have cap := z.after.epoch.capacity
  have max : (z.after.epoch.head.blocks.get r).weight ≤ 2^(j+1) := by
    rw [arr.trace.result.2]
    rw [z.count] at cap
    omega
  have seed : (a.start J site).chunks.flatten = UpperChain (a.start J site).live :=
    (build_ok _ _ {p} (Nat.add_pos_left (by decide) _) [p] (single_chain p).symm).1.1
  obtain ⟨levels, names, born, carry, eq, lines, mass, chunks⟩ :=
    certify_flight (planned_book book plan).1 cuts log ok.primary.large
      (peers.symm ▸ uniform_prefix unif) (peers.symm ▸ full) (by exact Nat.zero_lt_one) max seed
  let dest : Destination z.after (site.controls (scratchAddr J a.v)) (payloadAfter (a.start J site) levels) frame :=
    ⟨land.residual, r, land.active, land.distance, land.target, land.distinct, eq.symm ▸ land.rest,
      land.sep, land.short, eq.symm ▸ lines, eq.symm ▸ mass, eq.symm ▸ chunks⟩
  exact ⟨⟨out, levels, plan, names.trans peers, born.trans events, carry, dest⟩,
    rfl, rfl, rfl, rfl, eq⟩

end DCH.Unified.Bootstrap.Functor

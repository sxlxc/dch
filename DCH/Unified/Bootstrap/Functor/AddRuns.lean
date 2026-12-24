module

public import DCH.Unified.Bootstrap.Functor.AddPartition
import all DCH.Unified.Bootstrap.PrimaryCatalog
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


open IntervalTree Sentinels.Symbolic

def published (l : Layout j) (v : Slot j) :=
  publishRanks (consumed l.ranks).length v (pending l.ranks)

structure AddInput (s : AddStore J) (t : Mem J S) (x : Image S j) (ts f : Rows 12)
    {ticket : ℕ} (site : AddSite x.layout.metadata ts ticket) : Prop where
  heap : s.heap = ts ∪ (x.layout.metadata ∪ (x.layout.owned ∪ (x.rest ∪ f)))
  tickets : ts.Disjoint (x.layout.metadata ∪ (x.layout.owned ∪ (x.rest ∪ f)))
  md : x.layout.metadata.Disjoint (x.layout.owned ∪ (x.rest ∪ f))
  slots : x.layout.owned.Disjoint (x.rest ∪ f)
  nav : x.rest.Disjoint f
  clean : ∀ i : Fin J.regs, ((seedView J s).base (K := 48)).base.reg i = .nil ∨
    ((seedView J s).base (K := 48)).base.reg i = t.reg (ticketMap J S 18)
  arg : s.reg (seedMap J (inputReg J 0)) = .ptr ticket
  width : s.reg (edit J 3) = .scalar (rankBudget j)
  args : AddArgs J s site j

theorem AddInput.safe (input : AddInput s t x ts f site) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) : CallSafe12 (R := J.regs) ((seedView J s).base (K := 48)) := by
  obtain ⟨heap, tf, mf, ofr, rf, clean, _⟩ := input
  refine iss.safe ok _ (frame := f) ?_ ?_ clean
  · change s.heap = _
    obtain ⟨sep, tail⟩ := rows_disjoint_union_right.mp mf
    simp only [heap, ok.primary.heap, rows_union_assoc]
    rw [swap_left sep, swap_left (rows_disjoint_union_right.mp tail).1,
      swap_left (rows_disjoint_union_right.mp ofr).1]
  · rw [ok.primary.heap]
    simp only [rows_disjoint_union_left] at ⊢
    simp only [rows_disjoint_union_right] at tf mf ofr
    exact ⟨tf.2.2.2, rf, ofr.2, mf.2.2⟩

set_option maxHeartbeats 600000 in
theorem Issued.add_runs (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (fresh : p ∉ u.data.live)
    (input : AddInput s t x ts f site) (e : u.data.frame.Addition p) :
    let b := (u.book.intern p).ret
    ∃ a : Seed J b dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
      (x.layout.owned ∪ (x.rest ∪ f)) s,
    ∃ part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a,
    ∃ m y v c work,
      FinalCarry a site e part m ∧
      (primaryAdd12 J).Runs s y work (addLimit J s.size u.data.frame.epoch.count) ∧
      work + tournamentBank J (rankBudget j) (published x.layout v) ≤ x.layout.bank J + addRate J * (j+1) ∧
      BookAt t part.markedRows b dir ∧ SameTicketFields ts part.markedRows ∧
      Installed J b dir.tkAddr part.markedRows part.target y v c
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) := by
  have known := (u.book.intern_ok p).2.1
  have big := ok.primary.large
  have book := iss.book
  unfold BookAt at book
  obtain ⟨a, k, seed, cost⟩ := startAdd12_runs J s book big known u.data.frame.fresh
    input.heap input.tickets input.md (input.safe ok iss) input.arg input.width
  obtain ⟨part, m, final⟩ := iss.partition ok loc fresh input.nav input.slots e a
  obtain ⟨w, prepare, keys, _, held⟩ := prepareAdd12_runs J a known input.args part.plan
  have book' := (planned_book book part.plan).1
  have dir' : IssuedRows (u.book.intern p).ret dir.tkAddr part.markedRows :=
    ⟨book'.closed6, ticketPoints12 book'⟩
  let gs := consumed x.layout.ranks
  have len : part.levels.length = gs.length := by simpa using congrArg List.length part.peers
  have mass : promotedMass part.levels = (gs.map scanMass).sum := by
    simpa [List.map_map, promotedMass, Function.comp_def] using congrArg (fun vs => (vs.map scanMass).sum) part.peers
  have credit : carryCredit J (rankBudget j) part.levels = rankBankBefore J (rankBudget j) gs := by
    rw [← rankBankBefore_eq, part.peers]
  have depth : gs.length ≤ rankBudget j := by
    unfold gs consumed; rw [List.length_take]; exact (min_le_right ..).trans ok.primary.schedule.1
  obtain ⟨y, r, o, c, l, carry, pay, held'⟩ :=
    carryRanks12_runs J big dir' held part.ready (len.le.trans depth)
  rw [tierCalls part.events] at held'
  have pos : 0 < (payloadAfter (a.start J site) part.levels).weight := by
    rw [payloadAfter_weight]; exact Nat.add_pos_left (show 0 < 1 by decide) _
  obtain ⟨z, v, install, result, phi, live, wt⟩ := finishAdd12_runs J held' pos part.target book' rfl
  have run := Routine.seq_runs (ctl J 15) seed (Routine.seq_runs (ctl J 15) prepare
    (Routine.seq_runs (ctl J 15) carry install))
  refine ⟨a, part, m, z, v, c, _, final, run.mono le_rfl ?_, ?_, book',
    (part.plan.effects J).preserve, result⟩
  · have sz := seed.output_size
    have ps := prepare.output_size
    have cs := carry.output_size
    have bound : carrySpace J (promotedMass part.levels) ≤ carrySpace J u.data.frame.epoch.count :=
      Nat.mul_le_mul_left _ (mass.le.trans (ok.primary.volume J (cut_ranks _)))
    unfold addLimit; omega
  · unfold published Layout.bank
    conv => rhs; rw [cut_ranks x.layout.ranks]
    apply publishBudget
    rw [phi, live, wt, loc.count]
    rw [mass, len, credit] at pay
    exact addEstimate J big depth loc.bound cost pay

end DCH.Unified.Bootstrap.Functor

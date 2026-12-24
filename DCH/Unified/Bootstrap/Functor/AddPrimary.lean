module

public import DCH.Unified.Bootstrap.Functor.PublishAnchor
public import DCH.Unified.Bootstrap.Functor.PublishShape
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



def primaryRows (l : Layout j) := l.owned ∪ l.metadata

theorem FinalCarry.primary (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (fresh : p ∉ u.data.live) :
    ∃ clean, let l := posted m part v clean
      PrimaryRep12 J e.after (u.book.intern p).ret dir.tkAddr part.markedRows (primaryRows l) x.head l ∧
      RankShape l ∧ Tidy l ∧ y.reg (ctl J 2) = .ptr l.anchor := by
  obtain ⟨clean, path, blank⟩ := final.path ok iss loc ins fresh
  obtain ⟨slots, sep⟩ := final.slots ok iss loc ins clean
  have levels := final.levels ok loc ins
  have addr : v.addr = scratchAddr J a.v := ins.address
  have aligned : ∀ w ∈ (published x.layout v).flatten, w.Matches e.after := by
    rw [published_flatten]
    intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ins.aligned
    · exact final.arrival.stable _ mem
  refine ⟨clean, ?_, publish_shape ok.shape ok.primary.schedule.2 e final.arrival ins.route
    ins.aligned rfl rfl rfl, final.tidy ok iss loc ins clean, final.anchor ok loc ins clean⟩
  refine ⟨ok.primary.large, rfl, sep, rfl, final.spine ok iss loc ins clean, posted_unique ok ins clean,
    final.footprint ok loc ins clean, ok.primary.count, levels.fit, ?_, final.arrival.shape v ins.route,
    slots, aligned, final.mass ok ins, Nat.zero_le _, trivial, ?_, ?_, ?_, ?_, blank,
    final.marks ok iss loc fresh ins⟩
  · exact Levels.table (by rw [List.drop_zero]; exact levels)
  · change (p :: x.layout.points).toFinset = _
    rw [List.toFinset_cons, ok.primary.live, e.geometry]
  · exact List.nodup_cons.mpr ⟨fun h => fresh (ok.scan_named h).1, ok.primary.nodup⟩
  · rw [e.count]; exact Nat.succ_le_succ ok.primary.length
  · obtain ⟨w, rd, first, last, _, active, free, _⟩ := final.head ok iss loc v
    refine ⟨_, rd, ?_, free, ?_⟩
    · change w 3 = firstSlot (published x.layout v).flatten
      rw [published_flatten, active, ← addr]; rfl
    · rw [first, last]; exact path

end DCH.Unified.Bootstrap.Functor

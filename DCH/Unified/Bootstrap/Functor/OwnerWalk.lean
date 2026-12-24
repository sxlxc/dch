module

public import DCH.Unified.Bootstrap.Functor.RankOwner
import Mathlib.Tactic

/-! Executable owner walks. The prefix ends at the first surviving rank
outside the carry. The proof uses only reads of the old scan cells and
of fields 6 and 8 on the corresponding descriptors and tickets. -/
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

def selected (l : Layout j) (p : Point) := decide (p ∈ rankLive (consumed l.ranks))
def walkers (l : Layout j) := l.points.takeWhile (selected l)

theorem walkers_bound (ok : Valid J cp u x amount) :
    (walkers x.layout).length ≤ ((consumed x.layout.ranks).map scanMass).sum := by
  refine le_trans ?_ (moving_bound ok)
  unfold moving walkers
  change _ ≤ (x.layout.points.filter (selected x.layout)).length
  generalize x.layout.points = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases h : selected x.layout p <;> simp [h, ih]

def OwnerRead (d : Directory) (m ts : Rows 12) (cut : ℕ) (test : Point → Bool) (p : Point) :=
  ∃ base slot r, ∃ k : ℕ, ts.lookup (d.base p) = some base ∧ base 8 = .ptr slot ∧
    m.lookup slot = some r ∧ r 6 = .scalar k ∧ (k < cut ↔ test p = true)

theorem owner_walk {d : Directory} {old m before ts clean : Rows 12} {prev first last : Word}
    {ps : List Point} {ids : List ℕ} {cut : ℕ} {test : Point → Bool}
    (path : LivePath12 d old before prev first last ps ids clean) (dest : ℕ)
    (cells : ∀ i ∈ ids, ∀ r, old.lookup i = some r →
      ∃ r', m.lookup i = some r' ∧ r' 0 = r 0 ∧ r' 1 = r 1)
    (unique : (ps.map d.base).Nodup) (reads : ∀ p ∈ ps, OwnerRead d m ts cut test p) :
    ∃ out, OwnerPrefix m cut dest ts first ((ps.takeWhile test).map d.base) out := by
  induction path generalizing ts with
  | nil => exact ⟨_, .nil⟩
  | @cons a prev i row base p ps ids last clean rd tk _ _ _ _ _ _ ih =>
    obtain ⟨cell, read, ticket, next⟩ := cells i List.mem_cons_self row rd
    obtain ⟨r, slot, w, k, ptr, own, atSlot, rank, split⟩ := reads p List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at unique
    by_cases small : k < cut
    · have rest (q) (hq : q ∈ ps) : OwnerRead d m (putField ts (d.base p) 8 (.ptr dest)) cut test q := by
        have ne : d.base q ≠ d.base p := fun e => unique.1 (e ▸ List.mem_map_of_mem hq)
        unfold OwnerRead
        rw [putField_other ne]
        exact reads q (.tail _ hq)
      obtain ⟨out, tail⟩ := ih (fun j h => cells j (.tail _ h)) unique.2 rest
      rw [← next] at tail
      simp only [List.takeWhile_cons, split.mp small, ite_true, List.map_cons]
      exact ⟨out, .step read (ticket.trans tk) ptr own atSlot rank small tail⟩
    · simp only [List.takeWhile_cons, mt split.mpr small]
      exact ⟨_, .stop read (ticket.trans tk) ptr own atSlot rank (le_of_not_gt small)⟩

theorem owner_reads (ok : Valid J cp u x amount) {p : Point} (mem : p ∈ x.layout.points) :
    OwnerRead (ticketDir u.book x.dir.tkAddr) x.layout.metadata x.tickets
      (consumed x.layout.ranks).length (selected x.layout) p := by
  have live : p ∈ u.data.live := by
    change p ∈ u.data.frame.epoch.lines
    rw [← ok.primary.live]
    exact List.mem_toFinset.mpr mem
  obtain ⟨base, read, mark⟩ := ok.primary.marks p (live_named u live)
  rw [ite_eq_left live] at mark
  obtain ⟨v, mv, pv, _, owner, _⟩ := mark
  obtain ⟨k, r, rd, rank, test⟩ := owner_field ok live mv pv
  exact ⟨base, v.addr, r, k, read, owner, rd, rank, by simpa [selected] using test⟩

end DCH.Unified.Bootstrap.Functor

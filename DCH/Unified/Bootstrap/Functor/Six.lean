module

public import DCH.Unified.Bootstrap.Functor.IssuedNav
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

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


def Six (ts : Rows 12) (dir : TicketState) (n : ℕ) : Prop :=
  ∀ i w, ts.lookup i = some w → w 6 = .nil ∨ ∃ k ∈ Finset.range n, dir.tkAddr k = i

variable {ts ts' : Rows 12} {dir : TicketState} {n : ℕ} {p : Point} {t : Mem J S}

theorem Six.preserve (h : Six ts dir n) (same : SameTicketFields ts ts')
    (keys : ts'.keys = ts.keys) : Six ts' dir n := by
  intro i w rd
  obtain ⟨old, ro⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (keys ▸ (show i ∈ ts'.keys from Finmap.mem_of_lookup_eq_some rd)))
  obtain ⟨v, rv, keep⟩ := same _ _ ro
  obtain rfl := Option.some.inj (rd.symm.trans rv)
  rw [keep 6 (by decide) (by decide) (by decide)]
  exact h i old ro

theorem Six.enroll (h : Six ts dir n) {row : Fin 12 → Word} {a : ℕ}
    (eq : ts' = ts.insert (dir.tkAddr n) (Function.update row 6 (.ptr a))) :
    Six ts' dir (n + 1) := by
  intro i w rd
  by_cases e : i = dir.tkAddr n
  · exact .inr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), e.symm⟩
  rw [eq, Finmap.lookup_insert_of_ne _ e] at rd
  exact (h i w rd).imp_right fun ⟨k, mem, addr⟩ =>
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp mem)), addr⟩

theorem Issued.six (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount) :
    Six ts dir u.book.next := by
  intro i w rd
  by_cases old : i ∈ x.tickets.keys
  · obtain ⟨v, hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp old)
    rw [show w 6 = v 6 from iss.same i old v w hit rd 0]
    refine (ok.six _ _ hit).imp_right ?_
    rintro ⟨k, mem, addr⟩
    obtain ⟨known, tag⟩ := ok.old_line mem
    have st := iss.stable _ known
    rw [(u.book.intern_ok p).1.tag _ known, tag] at st
    exact ⟨k, mem, st.trans addr⟩
  exact .inl (iss.fresh i (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, old⟩) w rd 0)

theorem Valid.registry_copy (ok : Valid J cp u x amount) (sep : ts.Disjoint x.rest) :
    RegistryBlanks x.nav.c (ts ∪ x.rest) := by
  apply ok.blanks.copy
  intro k ref live
  have hit : Registry.Native.loc x.nav.c k ref ∈ x.rest.keys := by
    rw [nav_parts ok.nav ok.separate]
    exact Finset.mem_union_left _ (reg_struct live)
  have mem := Finmap.mem_keys.mp hit
  unfold Image.owned
  rw [Finmap.lookup_union_right (fun h => sep _ h mem),
    Finmap.lookup_union_right (fun h => ok.separate _ h mem)]

end DCH.Unified.Bootstrap.Functor

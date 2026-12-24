module

public import DCH.Unified.Bootstrap.Functor.Six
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


variable {ts : Rows 12} {T : Finset ℕ}

theorem ticket_pointer (hn : x.navigation u ts) (six : Six ts x.dir u.book.next)
    (sub : (ts ∪ x.rest).keys ⊆ T) {i w} (rd : ts.lookup i = some w) :
    ChartIndex.Within T (w 6) := by
  intro a ptr
  rcases six i w rd with nil | ⟨k, mem, rfl⟩
  · rw [nil] at ptr; cases ptr
  obtain ⟨v, hit, link⟩ := (hn.lineBounds k mem).2.2.2.2
  obtain rfl := Option.some.inj ((hn.ticketsSub _ _ rd).symm.trans hit)
  rw [link] at ptr
  cases ptr
  exact sub (hn.bkt.regIn none _ ((hn.liveLines k).mpr mem))

theorem registry_upper (hn : x.navigation u ts) (blanks : RegistryBlanks x.nav.c (ts ∪ x.rest))
    (sub : (ts ∪ x.rest).keys ⊆ T) :
    ∀ k ref, ref ∈ x.nav.c.nodes.live → ∀ w,
      (ts ∪ x.rest).lookup (Registry.Native.loc x.nav.c k ref) = some w → Upper T w := by
  intro k ref live w rd f hf a ptr
  let j : Fin 4 := ⟨f.val - 6, by omega⟩
  have eq : Fin.castAdd 2 f = Fin.natAdd 6 (Fin.castAdd 2 j) := by
    apply Fin.ext
    change f.val = 6 + (f.val - 6)
    omega
  have use : ¬ (k = none → (∃ n, ref = .line n) → 2 ≤ j.val) := by
    intro ok
    rw [eq, blanks k ref live w rd j ok] at ptr
    cases ptr
  push Not at use
  obtain ⟨rfl, ⟨i, rfl⟩, lt⟩ := use
  obtain ⟨⟨v, hit, low, high⟩, ⟨_, lo, _⟩, ⟨_, hi, _⟩, _⟩ :=
    hn.lineBounds i ((hn.liveLines i).mp live)
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  change f.val - 6 < 2 at lt
  have cases' : f = 6 ∨ f = 7 := by omega
  rcases cases' with rfl | rfl
  · change w 6 = .ptr a at ptr
    rw [low] at ptr; cases ptr; exact sub (Finmap.mem_of_lookup_eq_some lo)
  · change w 7 = .ptr a at ptr
    rw [high] at ptr; cases ptr; exact sub (Finmap.mem_of_lookup_eq_some hi)

end DCH.Unified.Bootstrap.Functor

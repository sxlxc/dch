module

public import DCH.Unified.Bootstrap.Functor.LinePort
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


open PolyNavZipper

variable {c : Registry.Native.Directory} {e : Registry.Native.Extra}
  {addr lo hi l h tk tk' : ℕ → ℕ} {pg : ℕ → PageSlot}
  {pt pt' : ℕ → Point} {tag tag' : Point → ℕ}
  {ts ts' rest : Rows 12} {res lines : Finset ℕ} {slot : ℕ → Slot S}
  {root nodes head : Word} {order arena : List ℕ} {m : RecordKeys.Mutable V}
  (hn : NavRep S c e addr lo hi l h tk pg pt tag ts (ts ∪ rest) res lines slot
    root nodes head order arena m)

include hn in
theorem isolate_change {ts' owned : Rows 12}
    (iso : PagesIsolated addr pg (ts ∪ rest) res slot (rootNodes m.tree.root))
    (apart : Disjoint ts'.keys (navStructKeys c addr lo hi l h pg (rootNodes m.tree.root) lines))
    (closed : Closed6 ts'.keys ts')
    (part : ∀ i row, ts'.lookup i = some row → owned.lookup i = some row)
    (kept : ∀ i ∈ (ts ∪ rest).keys, i ∉ ts'.keys → owned.lookup i = (ts ∪ rest).lookup i)
    (fresh : ∀ i ∉ (ts ∪ rest).keys, ∀ row, owned.lookup i = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a → a ∉ (ts ∪ rest).keys ∨ a ∈ ts'.keys) :
    PagesIsolated addr pg owned res slot (rootNodes m.tree.root) := by
  intro v hv i w rd nonfleet nonpage ne f a ptr hit
  have node : a ∈ navStructKeys c addr lo hi l h pg (rootNodes m.tree.root) lines :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hit⟩))
  have outside : a ∉ ts'.keys := fun h => Finset.disjoint_left.mp apart h node
  by_cases it : i ∈ ts'.keys
  · obtain ⟨r, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp it)
    obtain rfl := Option.some.inj ((part i _ read).symm.trans rd)
    exact outside (closed i _ read f a ptr)
  by_cases old : i ∈ (ts ∪ rest).keys
  · rw [kept _ old it] at rd
    exact iso v hv i w rd nonfleet nonpage ne f a ptr hit
  · have src : a ∈ (ts ∪ rest).keys :=
      (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸
        (show a ∈ ts.keys ∪ _ from Finset.mem_union_right _ node))).1
    exact (fresh i old w rd f a ptr).elim (fun h => h src) outside

theorem Valid.ticket_isolated (ok : Valid J cp u x amount)
    (sep : ts'.Disjoint x.rest) (inc : x.tickets.keys ⊆ ts'.keys) (closed : Closed6 ts'.keys ts') :
    PagesIsolated x.nav.addr x.nav.pg (ts' ∪ x.rest) x.nav.res x.slot
      (rootNodes (RecordKeys.Mutable.named u.book.tag u.data.idx).tree.root) := by
  refine isolate_change ok.nav ok.isolated ?_ closed
    (fun i row rd => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd) ?_ ?_
  · exact Finset.disjoint_left.mpr fun i it hd => sep i (Finmap.mem_keys.mp it)
      (Finmap.mem_keys.mp (by rw [nav_parts ok.nav ok.separate]; exact Finset.mem_union_left _ hd))
  · intro i _ ne
    rw [Finmap.lookup_union_right (fun h => ne (Finmap.mem_keys.mpr h)),
      Finmap.lookup_union_right (fun h => ne (inc (Finmap.mem_keys.mpr h)))]
  · intro i out row rd f a ptr
    have mem : i ∈ ts' := by
      by_contra no
      rw [Finmap.lookup_union_right no] at rd
      apply out
      rw [Finmap.keys_union]
      exact Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some rd)
    rw [Finmap.lookup_union_left mem] at rd
    exact Or.inr (closed _ _ rd _ _ ptr)

end DCH.Unified.Bootstrap.Functor

module

public import DCH.Unified.Merger.SiteWorklist.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger
namespace Atlas

variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

/-- A marked endpoint is the copy of a pivot. An equality endpoint
does not consume an entry merely because it delimits the site. -/
def Tracked (d : Atlas S T H) (x : Site) :=
  (x.leftUsed → (d.left x).point ∈ upperVertices S) ∧
  (x.rightUsed → (d.right x).point ∈ upperVertices S)

private theorem earlier {xs : List ℝ} (sorted : xs.Pairwise (· < ·))
    {i : ℕ} (hi : i < xs.length) {z} (mem : z ∈ xs) (lt : z < xs[i]) : 0 < i := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  rcases lt_trichotomy j i with h|e|h
  · omega
  · subst j; exact (lt_irrefl _ lt).elim
  exact (lt_asymm lt (sorted.rel_getElem_of_lt hi hj h)).elim

private theorem later {xs : List ℝ} (sorted : xs.Pairwise (· < ·))
    {i : ℕ} (hi : i < xs.length) {z} (mem : z ∈ xs) (lt : xs[i] < z) : i+1 < xs.length := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  rcases lt_trichotomy i j with h|e|h
  · omega
  · subst j; exact (lt_irrefl _ lt).elim
  exact (lt_asymm lt (sorted.rel_getElem_of_lt hj hi h)).elim

theorem Tracked.bounds (tr : d.Tracked x) (a : d.Agreement base)
    (fit : d.Fits x) (ready : Ready base x c)
    {i : ℕ} {m : Item} (hit : c.Uncolored i) (idx : x.inner[i-1]? = some (m.key,m.payload)) :
    x.leftUsed.toNat < i ∧ i + x.rightUsed.toNat ≤ x.inner.length := by
  obtain ⟨n,eq⟩ := List.getElem?_eq_some_iff.mp idx
  have hi : i-1 < (x.inner.map Prod.fst).length := by simpa using n
  have key : (x.inner.map Prod.fst)[i-1] = m.key := by rw [List.getElem_map,eq]
  have e := Nat.sub_add_cancel hit.real.1
  have unc := SiteEnd.Bits.uncolored (a.tests x fit c ready) (i-1) hi
  rw [e] at unc
  have mem := List.getElem_mem hi
  have range := fit.rows.extent _ mem
  rw [← fit.rows.key _ mem] at range
  have free := unc.mp hit
  have mid := (d.left x).pivot_interior (d.right x) _ range free.1 free.2
  rw [fit.rows.key _ mem] at mid
  have span := fit.order.1.le
  constructor
  · cases h : x.leftUsed
    · exact hit.real.1
    have prev := earlier fit.rows.sorted hi (fit.rows.complete _ (tr.1 h) ⟨le_rfl,span⟩) mid.1
    simp; omega
  cases h : x.rightUsed
  · exact hit.real.2
  have next := later fit.rows.sorted hi (fit.rows.complete _ (tr.2 h) ⟨span,le_rfl⟩) mid.2
  rw [List.length_map] at next
  simp; omega

end Atlas

end DCH.Unified.Merger.SiteWorklist

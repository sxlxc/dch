module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SearchFence
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Geometry
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeReady
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SelectionBill
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open PerturbCmp Filter Dispatch
open scoped Classical

def exteriorIds (x : Data) (root : ℕ) (d : WindowData) :=
  root :: (x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node ++
    (x.cuts false ++ x.cuts true).flatMap Cut.ids ++
    (d.exteriorSites false ++ d.exteriorSites true).flatMap SiteData.ids)

/-- Separate the borrowed caller heap, directory, permanent rows and worklist.
In particular no opened splitter can own a locator cache or an exterior row. -/
structure WindowPartition (s : State) (d : WindowData) (x : Data) (root : ℕ)
    (caller : Heap) (opened : List SiteData) : Prop where
  layout : ∃ core f, Split s.heap core caller ∧ Split core d.directory f ∧
    f.keys = (exteriorIds x root d ++ opened.flatMap SiteData.ids).toFinset ∧
    (exteriorIds x root d ++ opened.flatMap SiteData.ids).Nodup ∧
    (∀ b, Direct.Live x f b) ∧
    ∀ z ∈ d.exteriorSites false ++ d.exteriorSites true, Clean f z

def openingAllowance (L : List Point) := (treeRate + rate_sp * 78) * (1 + L.length)

/-- The polarity bit names the source of the forward pass. The replacement
packet is in the opposite lane. No execution or output witness is supplied. -/
structure TwoPhaseInput (s : State) (d : WindowData) (J : Inputs) (G : Finset Point)
    (old : ℕ) (opened : List SiteData) (I : Inputs) (K : Finset Point) (side : Bool)
    (pivot : Point) (L : List Point) (flip : Bool) (extraCredit : ℕ)
    : Prop extends OpenedFrame s d J G old opened where
  edit : PerturbedEdit I K (!side) pivot L J G flip
  uniform : ∀ z ∈ opened, z.polarity = side
  credit : archiveReserve opened ≤ archiveReserve d.windowSites + extraCredit
  allowance : extraCredit ≤ openingAllowance L
  initialMarks : Phase.origins opened ⊆ selectedSites d.windowSites
  inverted : ∀ z ∈ opened, z.closed = true →
    z.lo.kind = .inverted ∨ z.hi.kind = .inverted → z.entries ≠ []
  walk : ∀ z ∈ opened, ∀ b, action z = .walk b → Walk.target s z b ≠ .nil →
    ∃ v ∈ z.inner, Walk.target s z b = .ptr v.cache
  search : ∃ b : SearchBracket d, b.Registers s ∧ ∃ phy, Seed.Contains phy s.heap ∧
    (∀ i ∈ phy, i ∉ opened.flatMap SiteData.ids) ∧ b.Stored phy
  geometry : ∃ x root caller, x.lane = d.lane ∧ WindowPartition s d x root caller opened ∧
    ∀ᶠ τ in levels, ∃ w : GeometricWindow τ I J K G side pivot L flip x opened, w.opening = s.heap

variable {s d J G old xs I K side pivot L flip extra}

theorem TwoPhaseInput.nonempty (h : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    xs ≠ [] := by
  obtain ⟨_,_,_,_,_,geo⟩ := h.geometry
  obtain ⟨_,w,_⟩ := geo.exists
  intro empty
  have len := w.aligned.length_eq
  have len := len.trans (congrArg List.length empty)
  exact w.model.nonempty (List.length_eq_zero_iff.mp len)

theorem TwoPhaseInput.reserve_bound (h : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    archiveReserve (d.exteriorSites false) + archiveReserve (d.exteriorSites true) +
      archiveReserve xs ≤ old + openingAllowance L := by
  rw [← h.reserve,WindowData.reserve]
  have := h.credit
  have := h.allowance
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase

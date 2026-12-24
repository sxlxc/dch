module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.LiveFrame
public import DCH.Merger.ReestablishComplete
public import DCH.Merger.ReestablishCall
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open Historical Overlay PerturbCmp Filter Set
open scoped Classical

/-- The stationary chain is the source of the old forward archive. V and T
are the edited chain before and after the splice. -/
structure ArchiveWindow (S V T : Finset Point) (H D : Finset Shortcut) where
  a : SiteEnd S V H
  b : SiteEnd S V H
  p : SiteEnd S V H
  q : SiteEnd S V H
  archive : Sites (storedRows (UpperChain S) rfl) a b
  part : archive.Local p q
  prior : Opposite (K:=D) (storedRows (UpperChain V) rfl) archive.bands
  view : SpliceView
  l : Point
  r : Point
  fringe : FringeInput part prior view l r T
  domains : ∀ x ∈ Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x
  cursor : Reestablish.Cursor (UpperChain (discretize T H)) view.old.1

variable {S V T : Finset Point} {H D : Finset Shortcut}

/-- Retained endpoints carry their actual facing descriptor. A lost
endpoint is on the source roof and strictly above the new facing roof. -/
def OpenEnd (τ : Params) (high : Bool) (b : BoundRec) {e : SiteEnd S V H}
    (u : Updated T (discretize T H) H e) : Prop :=
  match u.current with
  | .fixed a => b.matches τ high a
  | .inverted _ _ _ => b.kind = .inverted ∧ b.line.isSome ∧
    b.vertex.eval τ = match e with
      | .selected old => old.origin
      | .equality old => if high then old.l else old.r

theorem OpenEnd.tracks {τ : Params} {high : Bool} {b : BoundRec}
    {p : PointCertificate S V H} {a : Former p T (discretize T H) H}
    (h : OpenEnd τ high b (.selected p a)) : Tracks b τ high a := by
  cases a with
  | retains => exact h
  | inverted => exact ⟨h.1,h.2.2⟩

/-- The closed splitter is colored on the actual payload of this cell,
with the exits from before the edit. A reverse cell has no forward payload. -/
def OpeningHistory (τ : Params) {tab : CandidateTable S} {p q : SiteEnd S V H} :
    Sites tab p q → List SiteData → Prop
  | .done _, zs => zs = []
  | .step (.forward p q a _ _) rest, z::zs =>
    a.saved.rows.items.map SiteInput.p = z.inner.map (Loc.eval τ) ∧
    (z.closed = true → ∃ c, SplitterFast.fastSplitter.closed z.handle z.entries c
      z.splitterPhi z.storage ∧ ExactColors (z:=z) a.saved.rows.items p.redExit q.blueExit c) ∧
    OpeningHistory τ rest zs
  | .step (.reverse ..) rest, _::zs => OpeningHistory τ rest zs
  | .step .., [] => False

def OpenBand (τ : Params) (T : Finset Point) (band : SiteBand S V H) (z : SiteData) : Prop :=
  z.inner.map (Loc.eval τ) = closedPart (UpperChain S) band.lo band.hi ∧
  ∃ p q : SiteEnd S V H,
    (band = .ordinary (.normal p q) ∨ ∃ e f, p = .equality e ∧ q = .equality f ∧
      band = .reversed (.equality e) (.equality f)) ∧
    ∃ (a : Updated T (discretize T H) H p) (b : Updated T (discretize T H) H q),
      OpenEnd τ false z.lo a ∧ OpenEnd τ true z.hi b

/-- The physical window includes both vertices of every edge meeting the
closed band. A sentinel at the right end contributes no extra vertex. -/
def openingSlice (T : Finset Point) (vs : List Loc) (lo hi : ℝ) :=
  let w := sharpWindow (UpperChain T) (upperChain_increasing T) lo hi
  let n := w.before.length
  let k := w.middle.length + 1
  (vs.take n, (vs.drop n).take k, (vs.drop n).drop k)

def OpeningStops (h : Heap) (lane : List Loc) (T : Finset Point)
    (band : SiteBand S V H) (z : SiteData) : Prop :=
  let (pre,vs,post) := openingSlice T lane band.lo band.hi
  ∀ back : Bool, (boundary z back).kind ≠ .inverted →
    field h z.addr (outer back) =
      (if back then Direct.last (pre ++ vs) else Direct.first (vs ++ post)) ∧
    field h (boundary z back).addr 3 =
      (if back then Direct.last pre else Direct.first post)

/-- Attach the historical splice to the very same perturbed lanes and
packet used by the physical edit. 'side' is the forward source lane. -/
structure GeometricWindow (τ : Params) (I J : Inputs) (K G : Finset Point)
    (side : Bool) (pivot : Point) (L : List Point) (flip : Bool) (x : Data)
    (opened : List SiteData) where
  model : ArchiveWindow ((painted τ J G).side side).toFinset
    ((painted τ I K).side (!side)).toFinset ((painted τ J G).side (!side)).toFinset
    (x.family τ (!side)) (x.family τ side)
  stationary : (painted τ I K).side side = (painted τ J G).side side
  old : model.view.old = TieBookWrapper.winner τ I K pivot
  fresh : model.view.fresh = (packet flip (!side) L).map (TaggedPoint.eval τ)
  opening : Heap
  history : OpeningHistory τ model.part.live opened
  aligned : model.part.live.bands.Forall₂ (fun band z =>
    OpenBand τ ((painted τ J G).side (!side)).toFinset band z ∧
    OpeningStops opening (x.lane (!side)) ((painted τ J G).side (!side)).toFinset band z) opened
  covers : ∀ u ∈ (painted τ J G).equalities \ (painted τ I K).equalities,
    u.1 ∈ Icc model.p.point.1 model.q.point.1

theorem ArchiveWindow.nonempty (w : ArchiveWindow S V T H D) : w.part.live.bands ≠ [] := by
  have width := w.fringe.width
  suffices ∀ {p q : SiteEnd S V H} (sites : Sites (storedRows (UpperChain S) rfl) p q),
      p.point.1 < q.point.1 → sites.bands ≠ [] from this _ width
  intro p q sites h
  cases sites with
  | done => exact (lt_irrefl _ h).elim
  | step => exact List.cons_ne_nil _ _

end DCH.Unified.Merger.DisjointCoreTwoPhase

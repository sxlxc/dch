module
public import DCH.Unified.Merger.DisjointCore.Graph
public import DCH.Merger.ReestablishComplete
public import DCH.Merger.InitialDirectional
public import DCH.Merger.BridgeEvent
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp Overlay Filter
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}

def Loc.eval (t : Params) (v : Loc) := v.point.eval t

def Line.exitAt (l : Line) (t : Params) (z : Point) : Prop :=
  ∃ q ∈ l.hitA, match l.hitB with
  | none => z.1 = (q.eval t).1 ∧ z.2 = lineYAt (l.a.eval t) (l.b.eval t) z.1
  | some r =>
    let m := homMeet (l.a.eval t) (l.b.eval t) (q.eval t) (r.eval t)
    m.2.2 ≠ 0 ∧ (m.1 / m.2.2, m.2.1 / m.2.2) = z

/-- A descriptor ready for the shadow probe includes the facing exit. -/
def BoundRec.matches (t : Params) (high : Bool) (b : BoundRec) : SiteEnd S T G → Prop
  | .equality e => b.kind = .equality ∧ b.vertex.eval t = (if high then e.l else e.r) ∧
    ∃ l ∈ b.line, Adjacent (upperVertices T) (l.a.eval t) (l.b.eval t) ∧
      e.point ∈ segment ℝ (l.a.eval t) (l.b.eval t)
  | .selected c => b.kind = .established ∧ b.vertex.eval t = c.origin ∧
    ∃ l ∈ b.line, Adjacent (upperVertices S) (l.a.eval t) (l.b.eval t) ∧
      (if high then l.a.eval t else l.b.eval t) = c.origin ∧
      l.exitAt t (if high then c.left else c.right)

def cellPoints {p q : SiteEnd S T G} : HeldCell tab p q → List Point
  | .payload a => a.saved.rows.items.map fun r => r.p
  | .joined _ _ _ _ _ full .. => full.items.map fun r => r.p

def cellBands {p q : SiteEnd S T G} : HeldSites tab p q → List (SiteBand S T G)
  | .done _ => []
  | .step (p:=a) (q:=b) _ rest => .ordinary (.normal a b) :: cellBands rest

/-- The correspondence is by cell and by ordered payload, including
suspended joined states and the duplicated endpoint of adjacent cells. -/
def aligned (t : Params) {p q : SiteEnd S T G} :
    HeldSites tab p q → List SiteData → Prop
  | .done _, ss => ss = []
  | .step (p:=a) (q:=b) c more, s::ss =>
    s.lo.matches t false a ∧ s.hi.matches t true b ∧
      s.inner.map (Loc.eval t) = cellPoints c ∧ aligned t more ss
  | .step .., [] => False

def Data.family (x : Data) (t : Params) (b : Bool) :=
  ((x.cuts b).filterMap fun k => k.symbolic.evalOption t).toFinset

def Data.selected (x : Data) : Finset Point :=
  ((x.both.flatMap fun s => [s.lo,s.hi]).filterMap fun b =>
    if b.kind = .established ∧ !b.vertex.virtual then some b.vertex.point.pt else none).toFinset

def Certified (t : Params) (A B : List Point) (G : Finset Shortcut)
    (ss : List SiteData) : Prop :=
  ∃ (chain : A = UpperChain A.toFinset)
    (pieces : List (HeldSegment B.toFinset G (storedRows A chain)))
    (groups : List (List SiteData)),
    pieces.map Seeding.columns = realBands A B ∧ groups.flatten = ss ∧
    pieces.Forall₂ (fun z rows => aligned t z.cells rows ∧
      SiteBand.Tiling (discretize B.toFinset G) z.a.point.1 z.b.point.1
        (cellBands z.cells)) groups

/-- A bridge can own an equality header even when neither adjoining
streak contains a selected vertex. Its two descriptors refer to the same
crossing, in opposite orientations. There is no splitter payload. -/
def atCrossing (t : Params) (J : Inputs) (b : Bool) (s : SiteData) (o : OwnerRec) :=
  let S := (J.side b).toFinset
  let T := (J.side (!b)).toFinset
  s.inner = [] ∧ o.left.side = b ∧ s.lo.vertex = o.leftSrc ∧ s.hi.vertex = o.rightSrc ∧
  ∃ (e : EdgeEquality S T ∅) (f : EdgeEquality T S ∅), e.point = f.point ∧
    s.lo.matches t true (.equality e) ∧ s.hi.matches t false (.equality f) ∧
    (o.left.eval t).1 < e.point.1 ∧ e.point.1 < (o.right.eval t).1

/-- A selected endpoint starts exactly one ordinary cell. Crossing headers
are separate, and every equality of the two roofs is indexed. -/
def archiveOrigins (t : Params) (ss : List SiteData) : Finset Point :=
  ((ss.filter fun s => s.lo.kind = .established).map fun s => s.lo.vertex.eval t).toFinset

def ArchiveSpacing (t : Params) (S T : Finset Point) (G : Finset Shortcut)
    (ss : List SiteData) : Prop :=
  ∃ (Q : Finset (PointCertificate S T G)) (X : Finset (EdgeEquality S T G)),
    Q.image PointCertificate.origin = archiveOrigins t ss ∧
    (∀ e : EdgeEquality S T G, e.point ∈ X.image EdgeEquality.point) ∧
    SpliceView.SpacedOn T G (GuardIndex.fields Q X) (Historical.forwardZone S T G)

def wellFormedTag (q : TaggedPoint) : Prop :=
  ∀ k, q.tag = .boundary k → q.pt = (0, 0)

theorem mem_activePool_of_wellFormed {q : TaggedPoint} {U : Finset Point}
    (tag : wellFormedTag q) (mem : q.pt ∈ U) : q ∈ activePool U := by
  obtain ⟨p, t⟩ := q
  cases t with
  | left => exact mem_activePool_left mem
  | right => exact mem_activePool_right mem
  | demoted => exact mem_activePool_demoted mem
  | boundary b =>
    have eq : p = (0, 0) := tag b rfl
    subst p
    exact mem_activePool_boundary U b

theorem wellFormedTag_of_mem_activePool {q : TaggedPoint} {U : Finset Point}
    (m : q ∈ activePool U) : wellFormedTag q := by
  unfold activePool at m
  rcases Finset.mem_union.mp m with m | m
  · rcases Finset.mem_union.mp m with m | m
    · rcases Finset.mem_union.mp m with m | m
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp m
        simp [wellFormedTag]
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp m
      simp [wellFormedTag]
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp m
    simp [wellFormedTag]
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp m
  exact fun _ _ => rfl

/-- The open interval between the borrowed guards is exactly the nonempty
run of vertices clipped by this cut. Either guard may belong to another cut. -/
structure Bracket (vs : List Loc) (c : Cut) (a b : Loc) : Prop where
  left : a ∈ vs
  right : b ∈ vs
  neLeft : a.shortcut ≠ some c.addr
  neRight : b.shortcut ≠ some c.addr
  leftTip : c.left.point ∈ vs.map Loc.point → a.point = c.left.point
  rightTip : c.right.point ∈ vs.map Loc.point → b.point = c.right.point
  nonempty : ∃ v ∈ vs, v.shortcut = some c.addr
  run : ∀ᶠ τ in levels, vs.Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1) ∧
    ∀ v ∈ vs, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (a.eval τ).1 (b.eval τ).1

def StrictLocal (k : Shortcut) (S T : Finset Point) : Prop :=
  ∀ p ∈ upperClosure S, p.1 ∈ k.extent (upperClosure T) →
    p.2 < k.height p.1 ∨ (p = k.left ∧ k.left ∈ T) ∨ (p = k.right ∧ k.right ∈ T)

theorem StrictLocal.shrink {k : Shortcut} {S T S' T' : Finset Point}
    (safe : StrictLocal k S T) (inner : upperClosure S' ⊆ upperClosure S)
    (outer : upperClosure T' ⊆ upperClosure T)
    (vertices : (↑T : Set Point) ⊆ upperVertices T) : StrictLocal k S' T' := by
  intro p hp hx
  have line : (p.1, k.height p.1) ∈ upperClosure T' := hx
  have tip {q : Point} (hq : q ∈ T) (mem : q ∈ upperClosure T') : q ∈ T' := by
    have extremal := vertices hq
    exact upperVertices_subset _ ⟨mem, fun a ha b hb hit => extremal.2 (outer ha) (outer hb) hit⟩
  have right : k.height k.right.1 = k.right.2 := by
    unfold Shortcut.height edgeSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
    ring
  rcases safe p (inner hp) (outer line) with lt | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact .inl lt
  · exact .inr (.inl ⟨rfl, tip h (by simpa [Shortcut.height] using line)⟩)
  · exact .inr (.inr ⟨rfl, tip h (by simpa only [right] using line)⟩)

structure Direction (t : Params) (J : Inputs) (x : Data) (b : Bool) : Prop where
  source : (x.lane b).map (Loc.eval t) = J.side b
  valid : ∀ c ∈ x.cuts b, (c.left.eval t).1 < (c.right.eval t).1
  active : ∀ k ∈ x.family t b, k.effective (J.side b).toFinset ∧
    k.Local (upperClosure (J.side (!b)).toFinset) (upperClosure (J.side b).toFinset)
  apart : (↑(x.family t b) : Set Shortcut).PairwiseDisjoint
    (fun k => k.extent (upperClosure (J.side b).toFinset))
  owners : ∀ v ∈ x.lane b, ∀ c ∈ x.cuts b, v.shortcut = some c.addr ↔
    ∃ k, c.symbolic.evalOption t = some k ∧ k.height (v.eval t).1 < (v.eval t).2
  cutPool : ∀ c ∈ x.cuts b, wellFormedTag c.left.point ∧ wellFormedTag c.right.point
  strictLocal : ∀ k ∈ x.family t b, StrictLocal k (J.side (!b)).toFinset (J.side b).toFinset
  brackets : ∀ c ∈ x.cuts b, ∃ a z, a ∈ x.lane b ∧ z ∈ x.lane b ∧
    a.shortcut ≠ some c.addr ∧ z.shortcut ≠ some c.addr ∧
    (c.left.point ∈ (x.lane b).map Loc.point → a.point = c.left.point) ∧
    (c.right.point ∈ (x.lane b).map Loc.point → z.point = c.right.point) ∧
    (∃ v ∈ x.lane b, v.shortcut = some c.addr) ∧
    (∀ v ∈ x.lane b, v.shortcut = some c.addr ↔
      (v.eval t).1 ∈ Set.Ioo (a.eval t).1 (z.eval t).1)
  polarity : ∀ s ∈ x.archive b, s.polarity = b
  crossings : ∀ s ∈ x.archive b, ∀ o ∈ s.owner, atCrossing t J b s o
  archive : Certified t (J.side b) (J.side (!b)) (x.family t (!b))
    ((x.serial b).filter fun s => s.owner.isNone)
  spaced : ArchiveSpacing t (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))
    ((x.archive b).filter fun s => s.owner.isNone)

def OwnerRec.edge (t : Params) (o : OwnerRec) := (o.left.eval t,o.right.eval t)

def OwnerRec.canonical (t : Params) (J : Inputs) (o : OwnerRec) :=
  o.right.side = (!o.left.side) ∧
  BridgeEvent (J.side o.left.side).toFinset (J.side o.right.side).toFinset
    (o.left.eval t) (o.right.eval t) (o.leftSrc.eval t) (o.rightSrc.eval t)

structure Certificate (t : Params) (J : Inputs) (x : Data) : Prop where
  directions : ∀ b, Direction t J x b
  hull : x.hull.map (Loc.eval t) = J.visible
  bridges : ((x.both.filterMap SiteData.owner).map (OwnerRec.edge t)).Perm
    (initialBridges J.left J.right).1
  incidence : x.Anchored ∨ x.Unanchored
  sources : ∀ s ∈ x.both, ∀ o ∈ s.owner, o.canonical t J

end DCH.Unified.Merger.DisjointCore

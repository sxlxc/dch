module
public import DCH.Unified.Merger.DisjointCore.Representation
import Mathlib.Tactic

/-! Before the shortcut pass the edited chains, tilings, incidences and cut
extents are already fixed. The marker spacing bound is a separate
obligation, discharged when the last shortcut pass completes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead volume Padded padded paddedVisible)
open scoped Classical
open PerturbCmp Overlay Filter

structure BareDirection (t : Params) (J : Inputs) (x : Data) (b : Bool) : Prop where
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

structure BareCertificate (t : Params) (J : Inputs) (x : Data) : Prop where
  directions : ∀ b, BareDirection t J x b
  hull : x.hull.map (Loc.eval t) = J.visible
  bridges : ((x.both.filterMap SiteData.owner).map (OwnerRec.edge t)).Perm
    (initialBridges J.left J.right).1
  incidence : x.Anchored ∨ x.Unanchored
  sources : ∀ s ∈ x.both, ∀ o ∈ s.owner, o.canonical t J

structure BareLogical (x : Data) (I : Inputs) (H : Finset Point) (u : Point → ℕ) : Prop where
  legal : I.Legal
  sources : ∀ b, (x.lane b).map Loc.point = source I H b
  names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I H p),
    v.point = real H (Tie.leader I H p) p ∧ v.addr = u p
  publicOrder : ∃ a b c d e f : Loc, d.base = none ∧ d ∈ x.hull ∧
    x.hull.map Loc.addr = [a.addr,b.addr,c.addr] ++ I.visible.map u ++ [d.addr,e.addr,f.addr]
  cuts : ∀ b, (x.cuts b).length ≤ (x.lane b).length
  capacity : slots x.both ≤ 256*volume I
  bypasses : x.Bypasses
  index : x.SiteIndex
  oriented : ∀ d, ∀ s ∈ x.archive d, ∀ b ∈ [s.lo, s.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ a ∈ l.hitA, ∀ c ∈ l.hitB,
      x.segment (!d) a a c ∨ ∃ k ∈ x.cuts (!d), k.left = a ∧ k.right = c
  cert : ∀ᶠ t in levels, BareCertificate t (painted t I H) x


variable {t : Params} {I J : Inputs} {H : Finset Point} {x : Data} {b : Bool} {u : Point → ℕ}

def SpacingAt (t : Params) (J : Inputs) (x : Data) :=
  ∀ b, ArchiveSpacing t (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))
    ((x.archive b).filter fun z => z.owner.isNone)

theorem Direction.bare (f : Direction t J x b) : BareDirection t J x b :=
  ⟨f.source,f.valid,f.active,f.apart,f.owners,f.cutPool,f.strictLocal,f.brackets,
    f.polarity,f.crossings,f.archive⟩

theorem Certificate.bare (c : Certificate t J x) : BareCertificate t J x :=
  ⟨fun d => (c.directions d).bare,c.hull,c.bridges,c.incidence,c.sources⟩

theorem Logical.bare (l : Logical x I H u) : BareLogical x I H u :=
  ⟨l.legal,l.sources,l.names,l.publicOrder,l.cuts,l.capacity,l.bypasses,l.index,l.oriented,
    l.cert.mono fun _ c => c.bare⟩

theorem BareCertificate.complete (c : BareCertificate t J x)
    (h : SpacingAt t J x) : Certificate t J x := by
  refine ⟨fun d => ?_,c.hull,c.bridges,c.incidence,c.sources⟩
  have f := c.directions d
  exact ⟨f.source,f.valid,f.active,f.apart,f.owners,f.cutPool,f.strictLocal,f.brackets,
    f.polarity,f.crossings,f.archive,h d⟩

theorem BareLogical.complete (l : BareLogical x I H u)
    (density : ∀ᶠ t in levels, SpacingAt t (painted t I H) x) : Logical x I H u :=
  ⟨l.legal,l.sources,l.names,l.publicOrder,l.cuts,l.capacity,l.bypasses,l.index,l.oriented,
    (l.cert.and density).mono fun _ ⟨c,h⟩ => c.complete h⟩

instance : CoeOut (Direction t J x b) (BareDirection t J x b) := ⟨Direction.bare⟩
instance : CoeOut (Certificate t J x) (BareCertificate t J x) := ⟨Certificate.bare⟩
instance : CoeOut (Logical x I H u) (BareLogical x I H u) := ⟨Logical.bare⟩

theorem BareLogical.geometry (l : BareLogical x I H u) :
    ∀ᶠ t in levels, Padded I (painted t I H) ∧ BareCertificate t (painted t I H) x ∧
      ∃ a b : List Point, a.length = 3 ∧ b.length = 3 ∧
        x.hull.map (Loc.eval t) = a ++ I.visible.map (Tie.image t.2 ∘ Tie.key I H) ++ b := by
  filter_upwards [padded l.legal H,l.cert,paddedVisible I H] with t good cert out
  obtain ⟨a,b,la,lb,eq⟩ := out
  exact ⟨good,cert,a,b,la,lb,cert.hull.trans eq⟩

theorem BareLogical.size (l : BareLogical x I H u) : x.all.length ≤ 8*volume I := by
  have len (b : Bool) := congrArg List.length (l.sources b)
  have a := len false
  have b := len true
  simp [source,CertRefine.PerturbBridge.wrap] at a b
  rw [Data.all,List.length_append,volume]
  omega

end DCH.Unified.Merger.DisjointCore

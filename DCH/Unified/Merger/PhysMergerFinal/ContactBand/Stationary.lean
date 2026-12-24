module
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Shift
import Mathlib.Tactic

/-! The retained physical splitter stores exactly the slice consumed by the
residual site, for every geometric interpretation of both archived endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


variable {τ : Params} {y z : SiteData}

structure Shifted (back : Bool) (a b : InitialEnd S T U H) (e : EdgeEquality S T H)
    (τ : Params) (y : SiteData) : Prop where
  hit : Hit back a b e
  shape : y.inner.map (Loc.eval τ) = closedPart (UpperChain S) (west back a e).point.1
    (east back b e).point.1

theorem Shifted.slice (m : Shifted back a b e τ y) {s : Slice (SiteInput S)}
    (rows : SliceRows a.point b.point s) :
    y.inner.map (Loc.eval τ) = (trim back e s).items.map SiteInput.p :=
  m.shape.trans (m.hit.trim_rows rows).points.symm

theorem Shifted.empty (m : Shifted back a b e τ y)
    (far : e.point.1 = (if back then a else b).point.1) : y.inner = [] := by
  have eq := m.hit.collapsed far
  have same : (west back a e).point.1 = e.point.1 := by
    cases back
    · rfl
    exact eq
  suffices y.inner.map (Loc.eval τ) = [] by simpa using this
  rw [m.shape,←eq,same]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v mv
  obtain ⟨mem,cut⟩ := List.mem_filter.mp mv
  have col : v.1 ∈ Icc e.point.1 e.point.1 := of_decide_eq_true cut
  have x := col.2.antisymm col.1
  have on := mem_upperChain.mp mem
  have p : v = e.point := Prod.ext x ((RoofSite.vertex_height on).trans
    ((congrArg (roof (UpperChain S)) x).trans e.height.symm))
  have ord := m.hit.restrict
  rw [←eq,same] at ord
  subst v
  exact ord.ordinary _ on ⟨le_rfl,le_rfl⟩ e.facing

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {side flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {s : State} {n : ℕ}
  {w : Work root I J K G u side flip p xs h f src out}

open Launch (oldInner oldOuter edited family End firstX lastX Trimmed)
abbrev Change (w : Work root I J K G u side flip p xs h f src out) (τ : Params)
    (i : End w τ) := Updated (edited w τ) (discretize (edited w τ) (family w τ)) (family w τ) i

theorem support (mem : z ∈ stream false w.hist) (lost : w.Decides z back .nil) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∀ e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ),
      axis (!back) e.point.1 ∈ Ioc (axis (!back) (firstX back i j)) (axis (!back) (lastX back i j)) →
      Inward.Before (!back) (oldInner w τ) (edited w τ) (firstX back i j) e.point.1 →
      ∀ y : SiteData,
        y.inner.map (Loc.eval τ) = Trim.band (!back) (oldInner w τ) e.point.1 (lastX back i j) →
        ∀ (l : Change w τ i) (r : Change w τ j), Shifted back l.current r.current e τ y := by
  filter_upwards [w.ordered,lost] with τ data bit
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨l,r,lo,_,hi,left,right,_⟩ := order.stationary_band mem
  intro i j low high e range above y shape a d
  have low' := Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis left low
  have high' := Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis right high
  have model : RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
      (family w τ) i.point.1 j.point.1 :=
    (RoofSite.on_domains ctx.fr.gp ctx.fr.dis
      (G:=family w τ) (fun k mk => (ctx.fr.cuts k mk).shrink Set.Subset.rfl ctx.fr.shrink)
      ctx.fr.domain).restrict (lo.trans_eq low') (high'.symm.trans_le hi)
  constructor
  · apply of_before
    · rw [a.point,d.point];exact model
    · cases back
      · exact (bit.2 i low).2 a
      exact (bit.2 j high).2 d
    · rw [a.point,d.point];exact range
    rw [a.point,d.point];exact above
  cases back
  · change _ = closedPart _ e.point.1 d.current.point.1
    rw [d.point];exact shape
  change _ = closedPart _ a.current.point.1 e.point.1
  rw [a.point];exact shape

theorem shifted (mem : z ∈ stream false w.hist) (lost : w.Decides z back .nil)
    (done : Trimmed w z y back s n) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (q : Exact.Query),
      Contact.Result w.ext (!back) τ (w.data.lane (!side)) (w.data.lane side) (edited w τ) e s q ∧
        ∀ (l : Change w τ i) (r : Change w τ j), Shifted back l.current r.current e τ y := by
  filter_upwards [support mem lost,done] with τ ok ready
  intro i j lo hi
  obtain ⟨e,q,range,above,res,shape,_⟩ := ready i j lo hi
  exact ⟨e,q,res,ok i j lo hi e range above y shape⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand

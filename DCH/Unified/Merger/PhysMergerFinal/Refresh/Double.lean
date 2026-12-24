module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.SecondHit
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Double
import Mathlib.Tactic

/-! The two contacts installed in memory induce a positive central refinement job and two sound reversed fragments. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {k : ℕ} {r : State} {x : SiteData}

open ContactBand (Change Double)

theorem geometry (mem : z ∈ stream false w.hist) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    TwoPhaseEngine.Second.Geometry (oldInner w τ) (edited w τ)
      (discretize (edited w τ) (family w τ)) (family w τ) i.point.1 j.point.1 := by
  filter_upwards [w.ordered] with τ data
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨l,r,lo,_,hi,left,right,_⟩ := order.stationary_band mem
  intro i j low high
  have low' := Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis left low
  have high' := Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis right high
  have cuts := fun k mk => (ctx.fr.cuts k mk).shrink Set.Subset.rfl ctx.fr.shrink
  have spans : ∀ x ∈ Set.Icc i.point.1 j.point.1,
      InnerSpan (UpperChain (oldInner w τ)) x ∧ InnerSpan (UpperChain (edited w τ)) x :=
    fun _ m => ctx.fr.domain _ ⟨(lo.trans_eq low').trans m.1,m.2.trans (high'.symm.trans_le hi)⟩
  exact ⟨RoofSite.on_domains ctx.fr.gp ctx.fr.dis cuts spans,cuts,ctx.fr.gp,ctx.fr.dis,spans⟩

theorem InstalledBoth.shifted (done : InstalledBoth w z y x s r n k)
    (mem : z ∈ stream false w.hist) (low : w.Decides z false .nil) (high : w.Decides z true .nil) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ e d : EdgeEquality (oldInner w τ) (edited w τ) (family w τ),
      x.lo.matches τ false (.equality e) ∧ x.hi.matches τ true (.equality d) ∧
      ∀ (l : Change w τ i) (r : Change w τ j), Double l.current r.current e d τ y x := by
  filter_upwards [ContactBand.support mem low,geometry mem,high,done.current] with τ ok geom lost ready
  intro i j lo hi
  obtain ⟨e,q,span,above,_,left,shape,_,_,d,p,range,prev,_,right,ord,items,_⟩ := ready i j lo hi
  refine ⟨e,d,left,right,?_⟩
  intro l r
  have first := ok i j lo hi e span above y shape l r
  apply Double.build first _ ((lost.2 j hi).2 r) _ _ ord items
  · rw [l.point,r.point];exact geom i j lo hi
  · rw [l.point,r.point];exact range
  rw [r.point];exact prev

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh

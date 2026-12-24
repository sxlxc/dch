module

public import DCH.Unified.Merger.SiteWorklist.Rules
public import DCH.Merger.ReopenInverted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open DCH.Merger Set

variable {S T U V : Finset Point} {H K : Finset Shortcut}
  {p q : PointCertificate S V K} {a : Former p T U H} {b : Former q T U H}
  {read : ℝ → SiteInput S}

private theorem available {xs : List ℝ} {c : ProtectedColoring xs.length}
    (rows : SiteRows read p.origin q.origin xs) (ord : p.origin.1 ≤ q.origin.1)
    (sep : p.right.1 < q.left.1) (bits : CurrentBits read a.red b.blue c)
    (inv : a.red = none ∨ b.blue = none)
    (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ i, c.Uncolored i := by
  rcases inv with l|r
  · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (rows.complete _ p.rays.vertex ⟨le_rfl,ord⟩)
    have same := rows.lookup p.rays.vertex ⟨le_rfl,ord⟩
    rw [←e] at same
    have dir := ((read xs[i]).ray.directions_congr p.rays same).2
    refine ⟨i+1,(bits.uncovered i hi).mpr ⟨by simp [l,siteRed],fun h => ?_⟩⟩
    apply sep.not_ge
    apply (leftTest_iff p q).mp
    simpa only [leftShadowTest,same,dir] using b.blue_shrinks _ shrunk h
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (rows.complete _ q.rays.vertex ⟨ord,le_rfl⟩)
  have same := rows.lookup q.rays.vertex ⟨ord,le_rfl⟩
  rw [←e] at same
  have dir := ((read xs[i]).ray.directions_congr q.rays same).1
  refine ⟨i+1,(bits.uncovered i hi).mpr ⟨fun h => ?_,by simp [r,siteBlue]⟩⟩
  apply sep.not_ge
  apply (rightTest_iff p q).mp
  simpa only [rightShadowTest,same,dir] using a.red_shrinks _ shrunk h

abbrev onKeys {es : Entries} (c : ProtectedColoring es.length) :=
  Splitter.ClosedTree.reindex c (show (es.map Prod.fst).length = es.length from List.length_map ..)

variable {x : Site} {s : Memory} {g f : Rows 10} {old c : ProtectedColoring x.inner.length}

/-- An actual suspended query with an absent facing color. Retraction
justifies the history and the old separated extents rule out a pause. -/
theorem reopen_runs (ld : Loaded (view s) x.cell) (nil : (view s).reg 33 = .nil)
    (mode : x.cell.closed = true)
    (tree : physSplitter.closed x.cell.splitterHandle x.inner old x.phi g)
    (heap : s.heap = g ∪ f) (dis : g.Disjoint f) (ready : Ready f x c)
    (rows : SiteRows read p.origin q.origin (x.inner.map Prod.fst))
    (ord : p.origin.1 ≤ q.origin.1) (sep : p.right.1 < q.left.1)
    (prev : SiteBits read p q (x.inner.map Prod.fst) (onKeys (es:=x.inner) old))
    (bits : CurrentBits read a.red b.blue (onKeys (es:=x.inner) c)) (inv : a.red = none ∨ b.blue = none)
    (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ t z work i m, query.Runs s t work (f.keys.card+room x) ∧
      saved (view s) (view t) ∧ c.Uncolored i ∧ x.inner[i-1]? = some (Item.key m,m.payload) ∧
      Splitter.Full.Output (low (view t)) (x.inner.take i) (x.inner.drop (i-1)) m f z ∧
      work + rate*z ≤ rate*x.phi + rate*(1+physSplitter.C)+5 := by
  have history : old.Shrinks c := freshHistory p q a b prev bits shrunk
  have ok : Compatible x g c := by simp only [Compatible,mode,ite_true];exact ⟨old,tree,history⟩
  obtain ⟨t,z,w,go,ans,k,cost⟩ := query_runs ld nil ok heap dis ready
  obtain ⟨i,m,u,idx,out⟩ := forced_split ans (available rows ord sep bits inv shrunk)
  exact ⟨t,z,w,i,m,go,k,u,idx,out,by simpa [price,opening,mode,Nat.add_assoc] using cost⟩

end Inversion

end DCH.Unified.Merger.SiteWorklist

module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayMatch
public import DCH.Unified.Merger.DisjointCoreTwoPhase.History
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Filter PerturbCmp Shadow Overlay

variable {S T V U : Finset Point} {G K : Finset Shortcut}
    {old : PointCertificate S V K} {z : SiteData} {t : Params}
    {lane : List Loc} {v : Loc} {n p : Option Loc}

def Tracks (b : BoundRec) (t : Params) (high : Bool) : Former old T U G → Prop
  | .retains c _ => b.matches t high (.selected c)
  | .inverted _ => b.kind = .inverted ∧ b.vertex.eval t = old.origin

/-- A selected origin is strictly below the facing roof. In particular,
resetting a tag cannot supply the geometry of a lost selection. -/
theorem Scan.Geometry.origin_below {d : Line} {x : Loc} {y : Option Loc} {back : Bool}
    {c : PointCertificate S T G} {lo hi : ℝ}
    (geom : Scan.Geometry t z back d x y c) (model : RoofSite S T U G lo hi) :
    let a := (boundary z back).vertex.eval t
    a.2 < roof (UpperChain U) a.1 := by
  have h := c.inside
  rw [← model.clipped] at h
  dsimp only
  rw [geom.vertex]
  exact (interior_iff_roof.mp h).2

theorem former_colors {x y : PointCertificate S V K}
    (a : ChainAt lane t S) (adj : ShadowNeighbors lane v n p)
    (c : SiteInput S) (pt : c.p = v.eval t)
    (lo : Accurate false v n z.lo t) (hi : Accurate true v p z.hi t)
    {l : Former x T U G} {r : Former y T U G}
    (left : Tracks z.lo t false l) (right : Tracks z.hi t true r) :
    (value false v n (facingLine z.lo),value true v p (facingLine z.hi)) =
      (decide (siteRed l.red c),decide (siteBlue r.blue c)) := by
  have ray : VertexRays S (v.eval t) := pt ▸ c.ray
  obtain ⟨d,e,_⟩ := shadow_rays a adj ray
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;> rw [decide_eq_true_eq]
  · cases l with
    | inverted =>
      simp [facingLine,left.1,value,siteRed,Former.red]
    | retains u =>
      obtain ⟨k,_,b,m,edge,_,exit⟩ := left
      have eq : z.lo.line = some b := m
      simp only [facingLine,k,↓reduceIte,eq]
      rw [lo b m _ exit edge.2.2.1 d,to_right a adj c pt]
      simp [siteRed,Former.red]
  cases r with
  | inverted =>
    simp [facingLine,right.1,value,siteBlue,Former.blue]
  | retains u =>
    obtain ⟨k,_,b,m,edge,_,exit⟩ := right
    have eq : z.hi.line = some b := m
    simp only [facingLine,k,↓reduceIte,eq]
    rw [hi b m _ exit edge.2.2.1 e,to_left a adj c pt]
    simp [siteBlue,Former.blue]

theorem former_oracle {f : Heap} (r : Reads f lane z) (sub : z.inner ⊆ lane)
    (len : z.keys.length = z.inner.length) :
    ∀ᶠ t in levels, ∀ {S T V U : Finset Point} {G K : Finset Shortcut}
      {x y : PointCertificate S V K} (l : Former x T U G) (d : Former y T U G)
      (rows : List (SiteInput S)), ChainAt lane t S → Tracks z.lo t false l →
      Tracks z.hi t true d → rows.map SiteInput.p = z.inner.map (Loc.eval t) →
      rows.Pairwise (fun u v => u.p.1 < v.p.1) →
      ∃ c, ExactColors (z:=z) rows l.red d.blue c ∧
        SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
          (lineWord (facingLine z.hi)) z.entries c := by
  have all : ∀ᶠ t in levels, ∀ i : Fin lane.length,
      Accurate false lane[i] lane[i.val+1]? z.lo t ∧
      Accurate true lane[i] (lane.take i.val).getLast? z.hi t :=
    eventually_all.mpr fun i => (accurate_eventually ..).and (accurate_eventually ..)
  filter_upwards [all] with t ready
  intro S T V U G K x y l d rows chain lo hi items ord
  obtain ⟨c,bits⟩ := site_coloring rows ord l.red d.blue
  have hlen := congrArg List.length items
  simp only [List.length_map] at hlen
  have eq : rows.length = z.entries.length := by simp [SiteData.entries,len,hlen]
  refine ⟨eq ▸ c,⟨eq,fun i h => by rw [inspect_cast,bits i h]⟩,r.oracle ?_⟩
  intro i
  have ix : i.val < rows.length := eq.symm ▸ i.isLt
  have ii : i.val < z.inner.length := by omega
  have same : rows[i.val].p = z.inner[i.val].eval t := by
    have atKey := congrArg (fun a : List Point => a[i.val]?) items
    simpa [List.getElem?_map,ix,ii] using atKey
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (sub (List.getElem_mem ii))
  have adj : ShadowNeighbors lane z.inner[i.val] lane[j+1]? (lane.take j).getLast? :=
    ⟨j,hj,e,rfl,rfl⟩
  obtain ⟨red,blue⟩ := ready ⟨j,hj⟩
  simp only [Fin.getElem_fin,e] at red blue
  refine ⟨_,_,_,?_,adj,?_⟩
  · change z.entries[i.val].2 = _
    simp [SiteData.entries]
  rw [inspect_cast,bits _ ix]
  exact (former_colors chain adj _ same red blue lo hi).symm

end DCH.Unified.Merger.DisjointCoreTwoPhase

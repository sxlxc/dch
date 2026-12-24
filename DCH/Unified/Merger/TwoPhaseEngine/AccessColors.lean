module
public import DCH.Unified.Merger.TwoPhaseEngine.UniformShadow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

open Filter PerturbCmp Shadow
variable {f g : Heap} {lane : List Loc} {z : SiteData} {t : Params}

def AccurateLane (f : Heap) (lane : List Loc) (t : Params) :=
  ∀ i : Fin lane.length, (∀ b, Visible f b → Accurate false lane[i] lane[i.val+1]? b t) ∧
    ∀ b, Visible f b → Accurate true lane[i] (lane.take i.val).getLast? b t

theorem simultaneous (f : Heap) (lane : List Loc) : ∀ᶠ t in levels, AccurateLane f lane t :=
  eventually_all.mpr fun _ => (accurate ..).and (accurate ..)

def Supported (f : Heap) (b : BoundRec) := b.kind = .established → Visible f b

variable {v : Loc} {n p : Option Loc} {S T : Finset Point} {G : Finset Shortcut}

theorem facing_colors {z : SiteData} (a : ChainAt lane t S) (adj : ShadowNeighbors lane v n p)
    (c : SiteInput S) (pt : c.p = v.eval t)
    (low : z.lo.kind = .established → Accurate false v n z.lo t) (high : z.hi.kind = .established → Accurate true v p z.hi t)
    {l r : SiteEnd S T G} (left : z.lo.matches t false l) (right : z.hi.matches t true r) :
    (value false v n (facingLine z.lo),value true v p (facingLine z.hi)) =
      (decide (siteRed l.redExit c),decide (siteBlue r.blueExit c)) := by
  have ray : VertexRays S (v.eval t) := pt ▸ c.ray
  obtain ⟨d,e,_⟩ := shadow_rays a adj ray
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;> rw [decide_eq_true_eq]
  · cases l with
    | equality u =>
      have k : z.lo.kind = .equality := left.1
      simp [facingLine,k,value,siteRed,SiteEnd.redExit]
    | selected u =>
      obtain ⟨k,_,b,m,edge,_,exit⟩ := left
      have eq : z.lo.line = some b := m
      simp only [facingLine,k,↓reduceIte,eq]
      rw [low k b m _ exit edge.2.2.1 d,to_right a adj c pt]
      simp [siteRed,SiteEnd.redExit]
  cases r with
  | equality u =>
    have k : z.hi.kind = .equality := right.1
    simp [facingLine,k,value,siteBlue,SiteEnd.blueExit]
  | selected u =>
    obtain ⟨k,_,b,m,edge,_,exit⟩ := right
    have eq : z.hi.line = some b := m
    simp only [facingLine,k,↓reduceIte,eq]
    rw [high k b m _ exit edge.2.2.1 e,to_left a adj c pt]
    simp [siteBlue,SiteEnd.blueExit]

/-- Both colors for an arbitrary descendant, at the same level as the parent. -/
theorem AccurateLane.colors (all : AccurateLane f lane t)
    (low : Supported f z.lo) (high : Supported f z.hi) (r : Reads g lane z)
    (sub : z.inner ⊆ lane) (len : z.keys.length = z.inner.length)
    {S T : Finset Point} {G : Finset Shortcut} (l d : SiteEnd S T G)
    (rows : List (SiteInput S)) (chain : ChainAt lane t S) (lo : z.lo.matches t false l)
    (hi : z.hi.matches t true d) (items : rows.map SiteInput.p = z.inner.map (Loc.eval t))
    (ord : rows.Pairwise (fun u v => u.p.1 < v.p.1)) :
    ∃ c, ExactColors (z:=z) rows l.redExit d.blueExit c ∧
      SplitterIO.Oracle shadowOracle coreOracleCost g (lineWord (facingLine z.lo))
        (lineWord (facingLine z.hi)) z.entries c := by
  obtain ⟨c,bits⟩ := site_coloring rows ord l.redExit d.blueExit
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
  obtain ⟨red,blue⟩ := all ⟨j,hj⟩
  simp only [Fin.getElem_fin,e] at red blue
  refine ⟨_,_,_,?_,adj,?_⟩
  · change z.entries[i.val].2 = _
    simp [SiteData.entries]
  rw [inspect_cast,bits _ ix]
  exact (facing_colors chain adj _ same (fun k => red _ (low k)) (fun k => blue _ (high k)) lo hi).symm

end DCH.Unified.Merger.TwoPhaseEngine.Access

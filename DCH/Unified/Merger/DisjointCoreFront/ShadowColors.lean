module
public import DCH.Unified.Merger.DisjointCoreFront.ShadowRays
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open Filter PerturbCmp Shadow
open scoped Classical

variable {lane : List Loc} {v : Loc} {n p : Option Loc} {t : Params} {S T : Finset Point}
  {G : Finset Shortcut}

theorem to_right (a : ChainAt lane t S) (adj : ShadowNeighbors lane v n p)
    (c : SiteInput S) (pt : c.p = v.eval t) (z : Point) :
    shadowAt false v n t z ↔ rightShadowTest c.ray z := by
  obtain ⟨_,ray⟩ := c
  dsimp at pt
  subst_vars
  have e := (shadow_rays a adj ray).2.2.1
  cases n <;> simp [rightShadowTest,e,shadowAt,Across,lineYAt,edgeSlope,div_mul_eq_mul_div]

theorem to_left (a : ChainAt lane t S) (adj : ShadowNeighbors lane v n p)
    (c : SiteInput S) (pt : c.p = v.eval t) (z : Point) :
    shadowAt true v p t z ↔ leftShadowTest c.ray z := by
  obtain ⟨_,ray⟩ := c
  dsimp at pt
  subst_vars
  have e := (shadow_rays a adj ray).2.2.2
  have flip (w : Point) : edgeSlope w (v.eval t) = edgeSlope (v.eval t) w := by
    unfold edgeSlope
    rw [← neg_div_neg_eq,neg_sub,neg_sub]
  cases p <;> simp [leftShadowTest,e,shadowAt,Across,flip]
  simp [edgeSlope,lineYAt,div_mul_eq_mul_div]

def Accurate (high : Bool) (v : Loc) (n : Option Loc) (b : BoundRec) (t : Params) :=
  ∀ l ∈ b.line, ∀ z, l.exitAt t z → (l.a.eval t).1 < (l.b.eval t).1 →
    (∀ w ∈ n, Directed high (v.eval t) (w.eval t)) →
    (value high v n (some l) = true ↔ shadowAt high v n t z)

theorem accurate_eventually (high : Bool) (v : Loc) (n : Option Loc) (b : BoundRec) :
    ∀ᶠ t in levels, Accurate high v n b t := by
  cases e : b.line with
  | none => exact Eventually.of_forall (by simp [Accurate,e])
  | some l =>
    filter_upwards [value_correct high v n l] with t h
    simpa [Accurate,e] using h

theorem colors_at {z : SiteData} (a : ChainAt lane t S) (adj : ShadowNeighbors lane v n p)
    (c : SiteInput S) (pt : c.p = v.eval t)
    (low : Accurate false v n z.lo t) (high : Accurate true v p z.hi t)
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
      rw [low b m _ exit edge.2.2.1 d,to_right a adj c pt]
      simp [siteRed,SiteEnd.redExit]
  cases r with
  | equality u =>
    have k : z.hi.kind = .equality := right.1
    simp [facingLine,k,value,siteBlue,SiteEnd.blueExit]
  | selected u =>
    obtain ⟨k,_,b,m,edge,_,exit⟩ := right
    have eq : z.hi.line = some b := m
    simp only [facingLine,k,↓reduceIte,eq]
    rw [high b m _ exit edge.2.2.1 e,to_left a adj c pt]
    simp [siteBlue,SiteEnd.blueExit]

end DCH.Unified.Merger.DisjointCoreFront

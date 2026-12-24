module

public import DCH.Merger.InitialFour
public import DCH.Merger.InitialFlanks
import Mathlib.Tactic

/-! The global marker condition needed by Replace follows from
the actual shortcut sweep, with the initial clipped chain as its input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

open OracleArray TreeSplitter
variable {cs : List (PointCertificate S T G)} {arr last : ColumnArray (UpperChain S)}
  {work energy : ℕ} {s : Sites table (.equality e) (.equality f)}

def Each (cs : List (PointCertificate S T G)) :=
  ∀ a b,(a,b)∈neighbors (gateList S T) → a.point.1<b.point.1 →
    BetweenRoofs (UpperChain S) (UpperChain T) a b →
    Four T G a.point.1 b.point.1 (streakMarkers a.point b.point
      ((cs.map Selected.ofCertificate).filter (inBand (a.point.1,b.point.1))))

theorem spacing (run : Load table cs arr ps last work energy) (saved : inside s=records ps)
    (w : Strip e f x y) (all_ : ∀ k : X,k.point.1∈Icc e.point.1 f.point.1)
    (cols : ps.map columns=realBands (UpperChain S) (UpperChain T)) (each : Each cs) :
    SpliceView.SpacedOn T G (fields s.certs s.equalities) (forwardZone S T G) := by
  rintro a va b vb c vc d vd t vt ab bc cd dt zone left right
  by_contra miss
  obtain ⟨p,mp,lp⟩ := left
  obtain ⟨q,mq,tq⟩ := right
  have low : p.1∈Icc e.point.1 f.point.1 := s.schedule.bounded _ (s.marker_fields.symm ▸ mp)
  have high : q.1∈Icc e.point.1 f.point.1 := s.schedule.bounded _ (s.marker_fields.symm ▸ mq)
  have bound := Icc_subset_Icc (low.1.trans lp) (tq.trans high.2)
  have width := ab.trans (bc.trans (cd.trans dt))
  have range := gate_range w all_
  obtain ⟨u,v,pair,l,r,sign⟩ := flanks w range width.le bound zone miss
  have lt := (l.trans width).trans r
  obtain ⟨pre,post,seq⟩ := neighbors_split pair
  have mu : u∈gateList S T := seq ▸ List.mem_append_right _ List.mem_cons_self
  have mv : v∈gateList S T := seq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self)
  have band : (u.point.1,v.point.1)∈ps.map columns := by
    rw [cols]
    exact (realBands_spec w.gp w.dis _).mpr ⟨u,v,pair,lt,sign,rfl⟩
  have four := (each _ _ pair lt sign).segments (markers run saved w mu mv range band)
  exact miss (four.spaced a va b vb c vc d vd t vt ab bc cd dt (Icc_subset_Icc l.le r.le)
    ⟨p,mp,lp⟩ ⟨q,mq,tq⟩)

theorem Directional.Runs.four {xs ys : List Point} {ha : xs=UpperChain xs.toFinset}
    {built : Directional xs ys ha} (run : built.Runs)
    (hb : ys=UpperChain ys.toFinset) (gp : GeneralPosition (xs.toFinset ∪ ys.toFinset : Finset Point))
    (dis : Disjoint xs.toFinset ys.toFinset) : Each built.certs := by
  obtain ⟨out,done,_,_,_,_,_,four⟩ := initialReal_correct (show (Inputs.mk xs ys).Legal from ⟨ha,hb⟩) gp dis
  have eq := Option.some.inj (done.symm.trans run.start)
  subst out
  intro a b pair lt low
  rw [run.labels]
  refine four a b ?_ lt ?_
  · rwa [ha,hb]
  · rwa [ha,hb]

end Seeding

end DCH.Merger

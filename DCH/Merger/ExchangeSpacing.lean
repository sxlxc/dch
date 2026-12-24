module

public import DCH.Merger.ExchangeStrip
public import DCH.Merger.ExchangeTurn
import Mathlib.Tactic

/-! The four-edge invariant in each direction survives a switch. A
weak forward interval either contains an equality marker or lies wholly
inside one strict reverse streak in the other view. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
    {s : Sites table (.equality e) (.equality f)} {r : Opposite (K:=K) other s.bands}
    {t : Sites other (.equality x) (.equality y)} {u : Opposite (K:=G) table t.bands}

namespace Strip
variable (w : Strip e f x y)
include w

private theorem flanks (rv : Opposite (K:=G) table t.bands)
    {z : ℝ} (pos : z∈Icc e.point.1 f.point.1) (neg : z∈reverseZone T S K) :
    (∃p∈fields rv.selections rv.crossings, p.1≤z) ∧
    (∃q∈fields rv.selections rv.crossings, z≤q.1) := by
  rw [←w.lo,←w.hi] at pos
  obtain ⟨i,j,hit,_,_,mid,_⟩ := t.negative_band pos neg
  obtain ⟨l,h,_,lo,hi,left,right,_⟩ := rv.lookup_named i j hit
  exact ⟨⟨i.point,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,(rv.crossing_iff _).mpr left,lo⟩),mid.1.le⟩,
    ⟨j.point,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h,(rv.crossing_iff _).mpr right,hi⟩),mid.2.le⟩⟩

omit w in
private theorem bounded (s : Sites table (.equality e) (.equality f)) (p : Point)
    (m : p∈fields s.certs s.equalities) : p.1∈Icc e.point.1 f.point.1 :=
  s.schedule.bounded p (s.marker_fields.symm ▸ m)

theorem spacing (rv : Opposite (K:=G) table t.bands) (same : s.certs=rv.selections) :
    SpliceView.SpacedOn T G (fields s.certs s.equalities) (forwardZone S T G) ↔
    SpliceView.SpacedOn T G (fields rv.selections rv.crossings) (reverseZone T S K) := by
  have sub := w.inclusion rv same
  constructor
  · rintro old a va b vb c vc d vd h vh ab bc cd dh zone ⟨p,mp,lp⟩ ⟨q,mq,hq⟩
    have range := Icc_subset_Icc ((bounded s p (sub mp)).1.trans lp) (hq.trans (bounded s q (sub mq)).2)
    have lt {z} (hz : z∈Icc a.1 h.1) := w.strict (range hz) (zone hz)
    obtain ⟨z,mz,pos⟩ := old a va b vb c vc d vd h vh ab bc cd dh
      (fun _ hz => (lt hz).le) ⟨_,sub mp,lp⟩ ⟨_,sub mq,hq⟩
    rcases Finset.mem_union.mp mz with sel|cross
    · exact ⟨_,Finset.mem_union_left _ (same ▸ sel),pos⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp cross
      exact ((lt pos).ne (i.height.symm.trans (w.forward.frontier_height i.facing (range pos)))).elim
  · rintro old a va b vb c vc d vd h vh ab bc cd dh zone ⟨p,mp,lp⟩ ⟨q,mq,hq⟩
    have range := Icc_subset_Icc ((bounded s p mp).1.trans lp) (hq.trans (bounded s q mq).2)
    by_contra miss
    have strict_ : Icc a.1 h.1 ⊆ reverseZone T S K := by
      intro z pos
      rcases w.distinguish s (range pos) (zone pos) with neg|⟨m,mm,at_⟩
      · exact neg
      · exact (miss ⟨m,mm,by rwa [at_]⟩).elim
    have le := (ab.trans (bc.trans (cd.trans dh))).le
    have aIn : a.1∈Icc a.1 h.1 := ⟨le_rfl,le⟩
    have hIn : h.1∈Icc a.1 h.1 := ⟨le,le_rfl⟩
    obtain ⟨z,mz,pos⟩ := old a va b vb c vc d vd h vh ab bc cd dh strict_
      (w.flanks rv (range aIn) (strict_ aIn)).1 (w.flanks rv (range hIn) (strict_ hIn)).2
    exact miss ⟨z,sub mz,pos⟩

theorem swapped_spacing (swap : Swapped s r t u)
    (fw : SpliceView.SpacedOn T G (fields s.certs s.equalities) (forwardZone S T G))
    (bw : SpliceView.SpacedOn S K (fields r.selections r.crossings) (reverseZone S T G)) :
    SpliceView.SpacedOn S K (fields t.certs t.equalities) (forwardZone T S K) ∧
    SpliceView.SpacedOn T G (fields u.selections u.crossings) (reverseZone T S K) :=
  ⟨(w.flip.spacing r swap.selections.1).mpr bw,(w.spacing u swap.selections.2.symm).mp fw⟩

end Strip

end Exchange

end DCH.Merger

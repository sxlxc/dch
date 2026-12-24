module
public import DCH.Unified.Merger.DisjointCore.Archive
public import DCH.Merger.RenewedSpacing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open DCH.Merger Set MarkerGap
open scoped Classical

/-- Away from renewed gaps an unmarked column keeps its old polarity,
vertices and lack of markers. The old markers still bracket the archive. -/
structure GapFrame (V T : Finset Point) (K N : Finset Shortcut) (F E : Finset Point)
    (Z W : Set ℝ) {S : Finset Point} {H : Finset Shortcut} (gs : List (MarkerGap S T H)) :
    Prop where
  ends : ∀ g ∈ gs, g.lo ∈ E ∧ g.hi ∈ E
  left : ∀ z ∈ E, ∃ p ∈ F, p.1 ≤ z.1
  right : ∀ z ∈ E, ∃ p ∈ F, z.1 ≤ p.1
  outside : ∀ x ∈ W, ¬ MarkedColumn E x → (∀ g ∈ gs, x ∉ g.slab) →
    x ∈ Z ∧ ¬ MarkedColumn F x ∧ ∀ p : Point, p.1 = x →
      p ∈ ClippedChain T N → p ∈ ClippedChain V K

variable {V S T : Finset Point} {K N H : Finset Shortcut} {F E M : Finset Point}
  {Z W : Set ℝ} {gs : List (MarkerGap S T H)}

theorem GapFrame.spacing (frame : GapFrame V T K N F E Z W gs)
    (old : SpliceView.SpacedOn V K F Z)
    (sep : (renewed gs.toFinset M : Set Shortcut).PairwiseDisjoint
      (fun k => k.extent (upperClosure T)))
    (clear : ∀ g ∈ gs, ∀ p ∈ M, p.1 ∉ g.slab)
    (localize : ∀ g ∈ gs, ∀ p ∈ ClippedChain T N, p.1 ∈ g.slab →
      p ∈ ClippedChain T (renewed gs.toFinset M)) :
    SpliceView.SpacedOn T N E W := by
  rintro a va b vb c vc d vd e ve ab bc cd de zone ⟨p,mp,lp⟩ ⟨q,mq,eq⟩
  by_contra miss
  have width := (ab.trans (bc.trans (cd.trans de))).le
  have ia : a.1 ∈ Icc a.1 e.1 := ⟨le_rfl,width⟩
  have ib : b.1 ∈ Icc a.1 e.1 := ⟨ab.le,(bc.trans (cd.trans de)).le⟩
  have ic : c.1 ∈ Icc a.1 e.1 := ⟨(ab.trans bc).le,(cd.trans de).le⟩
  have id_ : d.1 ∈ Icc a.1 e.1 := ⟨(ab.trans (bc.trans cd)).le,de.le⟩
  have ie : e.1 ∈ Icc a.1 e.1 := ⟨width,le_rfl⟩
  have off (x) (ix : x ∈ Icc a.1 e.1) (g) (mg : g ∈ gs) (hit : x ∈ g.slab) : False := by
    obtain ⟨l,r⟩ := frame.ends _ mg
    have lo : g.lo.1 < a.1 := lt_of_not_ge fun h => miss ⟨_,l,h,hit.1.le.trans ix.2⟩
    have hi : e.1 < g.hi.1 := lt_of_not_ge fun h => miss ⟨_,r,ix.1.trans hit.2.le,h⟩
    have get {v : Point} (m : v ∈ ClippedChain T N) (i : v.1 ∈ Icc a.1 e.1) :=
      localize g mg v m ⟨lo.trans_le i.1,i.2.trans_lt hi⟩
    exact renewed_gap_spacing (List.mem_toFinset.mpr mg) sep (clear g mg)
      (get va ia) (get vb ib) (get vc ic) (get vd id_) (get ve ie) ab bc cd de ⟨lo,hi⟩
  have keep {x} (ix : x ∈ Icc a.1 e.1) := frame.outside x (zone ix)
    (fun ⟨z,m,h⟩ => miss ⟨z,m,h.symm ▸ ix⟩) (off x ix)
  obtain ⟨l,ml,le⟩ := frame.left _ mp
  obtain ⟨r,mr,ge⟩ := frame.right _ mq
  obtain ⟨z,m,iz⟩ := old a ((keep ia).2.2 _ rfl va) b ((keep ib).2.2 _ rfl vb)
    c ((keep ic).2.2 _ rfl vc) d ((keep id_).2.2 _ rfl vd) e ((keep ie).2.2 _ rfl ve)
    ab bc cd de (fun _ i => (keep i).1) ⟨_,ml,le.trans lp⟩ ⟨_,mr,eq.trans ge⟩
  exact (keep iz).2.1 ⟨z,m,rfl⟩

end DCH.Unified.Merger.DisjointCoreBack

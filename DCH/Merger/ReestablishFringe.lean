module

public import DCH.Merger.ReestablishOpening
import Mathlib.Tactic

/-! For either end of the working slab, a cut returned by Phase I
determines an old inward equality and the opposite boundary splitter
that must be extended or joined. Both are recovered from old records. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "Rev" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "Prior" => discretize V G
local notation "U" => discretize T G
local notation "D" => discretize S K

def OpenAt (d : Bool) (tab : CandidateTable V) (e : Rev) (p : C) :=
  if d then Archived tab (.equality e) (.selected p) else Archived tab (.selected p) (.equality e)

/-- The second phase uses the marked equality on the old source edge
and its adjacent selected-to-equality (or equality-to-selected) splitter. -/
theorem Sites.fringe_named {a b p : Old} (sites : Sites table a b)
    (trace : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (d : Bool) (z : Point) (end_ : z=if d then r else l)
    (range : z.1∈Icc a.point.1 b.point.1) (ch : Choice d sites.certs sites.equalities z.1 v.old.1 p)
    (cut : roof (UpperChain U) p.point.1<roof (UpperChain S) p.point.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e : E) (old : Rev) (shield : C), p=.equality e ∧ old.point=e.point ∧
      key d e.point.1∈Ioo (key d z.1) (key d v.old.1) ∧ .selected shield∈trace.ends ∧ .equality old∈trace.ends ∧ Nonempty (OpenAt d tab old shield) := by
  cases ch with
  | outside near _ =>
    have bounds : p.point.1≤l.1 ∨ r.1≤p.point.1 := by
      cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at end_ <;> subst z
      · exact .inl ((owner_before false p).trans near.2.1)
      · exact .inr (neg_le_neg_iff.mp ((owner_before true p).trans near.2.1))
    have mem := endpoint_mem p
    rw [discretize_exact] at mem
    have after_ := (edit.guard_fiber left right bounds).mp mem
    rw [←discretize_exact] at after_
    exact (cut.not_ge ((site_height p).symm.le.trans (closure_iff_roof.mp after_).2)).elim
  | inside e _ arc near neg =>
    have vertex : z∈upperVertices V := by
      cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at end_ <;> subst z
      · exact (edit.old_left_link left).1
      · exact (edit.old_right_link right).2.1
    obtain ⟨u,f,el,fr,_,low,hi,_,nl,nr,⟨i,im,em,_,oldL⟩,j,jm,fm,_,oldR⟩ :=
      sites.boundary_splitters_named trace vertex range (lt_of_not_ge neg) gp dis cuts revCuts
    cases d
    · obtain rfl := equality_unique near nr
      exact ⟨_,fr,j,rfl,hi,arc,jm,fm,oldR⟩
    · obtain rfl := equality_unique near nl
      exact ⟨_,el,i,rfl,low,arc,im,em,oldL⟩

theorem Sites.fringe_stored {a b p : Old} (sites : Sites table a b)
    (trace : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (d : Bool) (z : Point) (end_ : z=if d then r else l)
    (range : z.1∈Icc a.point.1 b.point.1) (ch : Choice d sites.certs sites.equalities z.1 v.old.1 p)
    (cut : roof (UpperChain U) p.point.1<roof (UpperChain S) p.point.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e : E) (old : Rev) (shield : C), p=.equality e ∧ old.point=e.point ∧
      key d e.point.1∈Ioo (key d z.1) (key d v.old.1) ∧ Nonempty (OpenAt d tab old shield) := by
  obtain ⟨e,old,shield,x,y,arc,_,_,rec⟩ := sites.fringe_named trace edit left right d z end_ range ch cut gp dis cuts revCuts
  exact ⟨e,old,shield,x,y,arc,rec⟩

theorem Sites.fringe {a b p : Old} (sites : Sites table a b)
    {w : EdgeWindows V D} {arr last : ColumnArray (UpperChain V)}
    {out : List (List (CertifiedPiece S V G K))} {k : ℕ} (trace : StoredSecond w tab arr sites.bands last out k)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (d : Bool) (z : Point) (end_ : z=if d then r else l)
    (range : z.1∈Icc a.point.1 b.point.1) (ch : Choice d sites.certs sites.equalities z.1 v.old.1 p)
    (cut : roof (UpperChain U) p.point.1<roof (UpperChain S) p.point.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e : E) (old : Rev) (shield : C), p=.equality e ∧ old.point=e.point ∧
      key d e.point.1∈Ioo (key d z.1) (key d v.old.1) ∧ Nonempty (OpenAt d tab old shield) := by
  exact sites.fringe_stored trace.opposite.some edit left right d z end_ range ch cut gp dis cuts revCuts

end DCH.Merger.Historical

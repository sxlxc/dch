module
public import DCH.Unified.Merger.SpineCore.Edit
public import DCH.Unified.Merger.SpineCore.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}

open Physical.PaperReplace.Stations (monotone_faces interval_member)

def Exact (s : Sites table a e) (d : Bool) (y : ℝ) (p : SiteEnd S V H) :=
  ∀ q ∈ ends s.certs s.equalities, key d (face d q).1 ≤ key d y →
    key d q.point.1 ≤ key d p.point.1

theorem sharpen (s : Sites table a e)
    (ch : Historical.Choice d s.certs s.equalities y mid p) :
    ∃ q, Historical.Choice d s.certs s.equalities y mid q ∧ Exact s d y q := by
  cases ch with
  | inside e inc arc near neg =>
    exact ⟨_,.inside e inc arc near neg,fun q _ h => (owner_before d q).trans (h.trans arc.1.le)⟩
  | outside prior sign =>
    let good := (ends s.certs s.equalities).filter fun t => key d (face d t).1 ≤ key d y
    obtain ⟨u,hu,maxi⟩ := good.exists_max_image (fun t => key d t.point.1)
      ⟨p,Finset.mem_filter.mpr ⟨prior.1,prior.2.1⟩⟩
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hu
    have ex : Exact s d y u := fun _ n j => maxi _ (Finset.mem_filter.mpr ⟨n,j⟩)
    refine ⟨u,.outside ⟨m,h,?_⟩ sign,ex⟩
    intro q mq ok
    have le := ex q mq ok
    rcases le.eq_or_lt with eq|lt
    · rw [SiteEnd.column_injective (key_inj d eq)]
    cases d
    · obtain ⟨part⟩ := s.slice ((s.index _).mp mq) ((s.index _).mp m) lt
      exact (monotone_faces part.live).1
    obtain ⟨part⟩ := s.slice ((s.index _).mp m) ((s.index _).mp mq) (neg_lt_neg_iff.mp lt)
    exact neg_le_neg (monotone_faces part.live).2

def Sharp (w : History.Guarded τ S V T H L ss us v l r own) :=
  Exact w.pair.archive false l.1 w.faces.p ∧ Exact w.pair.archive true r.1 w.faces.q

theorem refine_guards (w : History.Guarded τ S V T H L ss us v l r own) :
    ∃ u : History.Guarded τ S V T H L ss us v l r own, Sharp u := by
  obtain ⟨p,lp,one⟩ := sharpen _ w.faces.first
  obtain ⟨q,rq,two⟩ := sharpen _ w.faces.last
  have left : p.point.1 < v.old.1 := lp.bound (w.facts.valid.old_left_link w.facts.west).2.2.1
  have right := neg_lt_neg_iff.mp (rq.bound (neg_lt_neg
    (w.facts.valid.old_right_link w.facts.east).2.2.1))
  obtain ⟨part⟩ := w.pair.archive.slice ((w.pair.archive.index _).mp lp.record)
    ((w.pair.archive.index _).mp rq.record) (left.trans right)
  exact ⟨⟨w.pair,⟨p,q,part,w.faces.low,w.faces.high,lp,rq,left,right,w.faces.domains⟩,
    w.facts⟩,one,two⟩

end Seek

end DCH.Unified.Merger.SpineCore

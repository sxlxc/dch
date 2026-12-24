module

public import DCH.Merger.RimIncidence
import Mathlib.Tactic

/-! Extending any general-position subset of a fixed finite set.
The old set itself can contain conflicting incidences, which allows
one choice of outer vertices to serve a whole finite edit history. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

theorem pair_cases (h : PairLine (insert p S : Finset Point) a) :
    PairLine S a ∨ OnLine a p ∧ ∃q∈S,OnLine a q := by
  obtain ⟨l,ml,r,mr,ne,hl,hr⟩ := h
  rcases Finset.mem_insert.mp ml with rfl|ml <;> rcases Finset.mem_insert.mp mr with eq|mr
  · exact (ne eq.symm).elim
  · exact .inr ⟨hl,_,mr,hr⟩
  · exact .inr ⟨eq ▸ hr,_,ml,hl⟩
  · exact .inl ⟨_,ml,_,mr,ne,hl,hr⟩

theorem Avoids.triples (avoid : Avoids R p) (sub : S⊆R) (gp : GeneralPosition S) :
    NoThreeCollinear (insert p S : Finset Point) := by
  intro l a am b bm c cm ha hb hc
  by_contra! bad
  obtain ⟨ab,ac,bc⟩ := bad
  rcases Finset.mem_insert.mp am with ap|am
  · subst a
    exact avoid.pair sub ⟨b,(Finset.mem_insert.mp bm).resolve_left ab.symm,c,
      (Finset.mem_insert.mp cm).resolve_left ac.symm,bc,hb,hc⟩ ha
  rcases Finset.mem_insert.mp bm with bp|bm
  · subst b
    exact avoid.pair sub ⟨a,am,c,(Finset.mem_insert.mp cm).resolve_left bc.symm,ac,ha,hc⟩ hb
  rcases Finset.mem_insert.mp cm with cp|cm
  · subst c
    exact avoid.pair sub ⟨a,am,b,bm,ab,ha,hb⟩ hc
  exact (gp.triples l _ am _ bm _ cm ha hb hc).elim ab (fun t => t.elim ac bc)

theorem Avoids.position (avoid : Avoids R p) (sub : S⊆R) (gp : GeneralPosition S)
    (fresh : ∀z∈R,p.1≠z.1) : GeneralPosition (insert p S : Finset Point) := by
  refine ⟨?_,avoid.triples sub gp,?_⟩
  · intro a ma b mb he
    rcases Finset.mem_insert.mp ma with rfl|ma <;> rcases Finset.mem_insert.mp mb with eq|mb
    · exact eq.symm
    · exact (fresh _ (sub mb) he).elim
    · subst b
      exact (fresh _ (sub ma) he.symm).elim
    · exact gp.columns ma mb he
  · intro a b c ha hb hc ab ac bc z za zb zc
    have two {a b : Point} (ne : a≠b) (az : OnLine a z) (bz : OnLine b z)
        (ap : OnLine a p) (bp : OnLine b p) : z∈(insert p S : Finset Point) :=
      Finset.mem_insert.mpr (.inl (unique (switch az) (switch bz) (switch ap) (switch bp) ne))
    rcases pair_cases ha with ha|⟨ap,u,um,hu⟩ <;>
      rcases pair_cases hb with hb|⟨bp,v,vm,hv⟩ <;>
      rcases pair_cases hc with hc|⟨cp,w,wm,hw⟩
    · exact Finset.mem_insert_of_mem (gp.concurrency a b c ha hb hc ab ac bc z za zb zc)
    · exact Finset.mem_insert_of_mem (avoid.concurrence sub ha hb ab cp wm hw za zb zc)
    · exact Finset.mem_insert_of_mem (avoid.concurrence sub ha hc ac bp vm hv za zc zb)
    · exact two bc zb zc bp cp
    · exact Finset.mem_insert_of_mem (avoid.concurrence sub hb hc bc ap um hu zb zc za)
    · exact two ac za zc ap cp
    · exact two ab za zb ap bp
    · exact two ab za zb ap bp

end Rim

end DCH.Merger

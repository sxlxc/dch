module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Rim Tie Filter Overlay Seeding
variable {I : Inputs} {K : Finset Point} {p : Point} {b : Bool} {f : Rim.Frame}

def Flanks (A : Inputs) (b : Bool) (p : Point) :=
  ∃ l ∈ upperVertices (A.side b).toFinset, ∃ r ∈ upperVertices (A.side b).toFinset,
    l.1 < p.1 ∧ p.1 < r.1 ∧ Covers (A.side (!b)).toFinset (A.side b).toFinset l.1 r.1

private theorem flank_intro {A : Inputs} (ok : A.Legal) {x y : Point}
    (l : x ∈ A.side b) (r : y ∈ A.side b) (lo : x.1 < p.1) (hi : p.1 < y.1)
    (cross : Covers (A.side (!b)).toFinset (A.side b).toFinset x.1 y.1) : Flanks A b p :=
  let src := BaseChain.of_canonical (ok.side_canonical b)
  ⟨x,(src.vertices x).mp l,y,(src.vertices y).mp r,lo,hi,cross⟩

theorem painted_flanks {R : Finset Point} (legal : I.Legal) (mp : p ∈ R) (hs : f.Suitable R)
    (sub : I.points ⊆ R)
    (C : Coding (f.full R)) (K : Finset Point) (b : Bool)
    (pad : TieBookWrapper.Padded I (C.paint K (f.pad I))) :
    Flanks (C.paint K (f.pad I)) b (C.send (key I K p)) := by
  let A := f.pad I
  obtain ⟨_,_,w⟩ := wings K legal hs sub C
  obtain ⟨_,one,two⟩ := w.cover pad.general pad.apart
  have dom := Tie.confined f (I:=I) sub
  have point : key I K p ∈ pool (f.full R) :=
    mem_pool.mpr (f.hidden.ext _ (f.outer.ext _ (f.gate.ext _ (f.inner.ext _ mp))))
  have gl : key A K f.gate.left ∈ pool (f.full R) :=
    mem_pool.mpr (dom (upperVertices_subset _ (hs.wings (I:=I) sub).leftTop))
  have gr : key A K f.gate.right ∈ pool (f.full R) :=
    mem_pool.mpr (dom (upperVertices_subset _ (hs.wings (I:=I) sub).rightTop))
  cases b
  · have lm : f.inner.left ∈ A.left := by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]
    have rm : f.inner.right ∈ A.left := by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]
    have l : mark K false f.inner.left ∈ pool (f.full R) :=
      mem_pool.mpr (dom (side_in (I:=A) (d:=false) lm))
    have r : mark K false f.inner.right ∈ pool (f.full R) :=
      mem_pool.mpr (dom (side_in (I:=A) (d:=false) rm))
    have ml := List.mem_map_of_mem (f:=C.cell K false) lm
    have mr := List.mem_map_of_mem (f:=C.cell K false) rm
    refine flank_intro (b:=false) pad.legal ml mr ?_ ?_ ?_
    · exact
      C.order (mark K false f.inner.left) l (key I K p) point (hs.a.before p mp)
    · exact C.order (key I K p) point (mark K false f.inner.right) r (hs.a.after p mp)
    exact two.weaken (C.order (key A K f.gate.left) gl (mark K false f.inner.left) l (hs.b.before f.inner.left (Ends.mem.mpr (.inr (.inl rfl))))).le
        (C.order (mark K false f.inner.right) r (key A K f.gate.right) gr (hs.b.after f.inner.right (Ends.mem.mpr (.inl rfl)))).le
  refine flank_intro (b:=true) pad.legal (List.mem_toFinset.mp w.first)
    (List.mem_toFinset.mp w.last) ?_ ?_ one
  · exact C.order _ gl _ point (hs.b.before p (f.inner.ext _ mp))
  exact C.order _ point _ gr (hs.b.after p (f.inner.ext _ mp))

theorem flanks (legal : I.Legal) (mp : p ∈ I.visible) (K : Finset Point) (b : Bool) :
    ∀ᶠ τ in levels, Flanks (painted τ I K) b (TieBookWrapper.winner τ I K p) := by
  filter_upwards [supported I.points,TieBookWrapper.padded legal K] with τ sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I K hc] at pad ⊢
  have cover := painted_flanks legal (Tie.visible_point mp) hs (Finset.Subset.refl _) C K b pad
  rw [hc] at cover
  exact cover

end DCH.Unified.Merger.DisjointCoreWindow.History

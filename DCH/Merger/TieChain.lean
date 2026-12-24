module

public import DCH.Merger.TieInput
import Mathlib.Tactic

/-! The encoded chain is the ordered list of the highest-priority copies of the original strict vertices. The same proof handles a single input and the merged output. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

def Selects (B : Finset Mark) (pick : Point → Mark) : Prop :=
  ∀p∈B.image Mark.pt,(pick p).pt=p ∧ pick p∈B ∧ Winner B (pick p)

theorem Winner.unique (m : a∈B) (n : b∈B) (one : Winner B a) (two : Winner B b)
    (eq : a.pt=b.pt) : a=b :=
  Mark.ext_score eq (le_antisymm (two _ m eq) (one _ n eq.symm))

theorem Coding.chain (C : Coding R) (sub : B⊆pool R) (both : Bracketed B)
    {pick : Point → Mark} (select : Selects B pick) :
    UpperChain (B.image C.send)=(UpperChain (B.image Mark.pt)).map (C.send ∘ pick) := by
  have mem (p) (m : p∈UpperChain (B.image Mark.pt)) := upperVertices_subset _ (mem_upperChain.mp m)
  have inc : ((UpperChain (B.image Mark.pt)).map (C.send ∘ pick)).Pairwise
      (fun p q => p.1<q.1) := by
    apply List.pairwise_map.mpr
    apply (upperChain_increasing _).imp_of_mem
    intro p q mp mq lt
    obtain ⟨a,b,_⟩ := select _ (mem _ mp)
    obtain ⟨c,e,_⟩ := select _ (mem _ mq)
    apply C.order _ (sub b) _ (sub e)
    rwa [Mark.x,Mark.x,a,c]
  have nd {xs : List Point} (h : xs.Pairwise (fun p q => p.1<q.1)) : xs.Nodup :=
    h.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have ord := upperChain_increasing (B.image C.send)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) ord inc
  apply (List.perm_ext_iff_of_nodup (nd ord) (nd inc)).mpr
  intro q
  rw [mem_upperChain,List.mem_map]
  constructor
  · intro shown
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp (upperVertices_subset _ shown)
    obtain ⟨hv,own⟩ := (C.reveal B sub both a m).mp shown
    obtain ⟨pt,live,prefer⟩ := select _ (Finset.mem_image_of_mem _ m)
    exact ⟨a.pt,mem_upperChain.mpr hv,congrArg C.send (Winner.unique live m prefer own pt)⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨pt,m,own⟩ := select _ (mem p hp)
    exact (C.reveal B sub both _ m).mpr ⟨pt.symm ▸ mem_upperChain.mp hp,own⟩

theorem on_points (I : Inputs) (H : Finset Point) (d : Bool) :
    (onSide I H d).image Mark.pt=(I.side d).toFinset := by
  rw [onSide,Finset.image_image]
  change (I.side d).toFinset.image id=_
  rw [Finset.image_id]

theorem on_select (I : Inputs) (H : Finset Point) (d : Bool) :
    Selects (onSide I H d) (mark H d) := by
  intro p m
  rw [on_points] at m
  refine ⟨rfl,on_mem H (List.mem_toFinset.mp m),?_⟩
  intro a ma eq
  obtain ⟨q,mq,rfl⟩ := Finset.mem_image.mp ma
  change q=p at eq
  rw [eq]

theorem on_bracket (I : Inputs) (H : Finset Point) (d : Bool) : Bracketed (onSide I H d) := by
  intro a ma b mb _ diff
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ma
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp mb
  simp at diff

theorem Coding.legal (C : Coding R) (sub : I.points⊆R) (old : I.Legal) (H : Finset Point) :
    (C.paint H I).Legal := by
  have canonical (d : Bool) : (C.paint H I).side d=UpperChain ((C.paint H I).side d).toFinset := by
    have inc := (on_marks I H d).trans (within H sub)
    rw [C.rows,C.chain inc (on_bracket I H d) (on_select I H d),on_points,←old.side_canonical,C.side]
    rfl
  exact ⟨canonical false,canonical true⟩

end DCH.Merger.Tie

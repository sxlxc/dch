module
public import DCH.Unified.Merger.DisjointCoreWindow.ClosedContacts
public import DCH.Unified.Merger.DisjointCoreWindow.EndpointProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

variable {x : Data} {r : ℕ} {h : Heap} {d : Bool} {I J : Inputs} {t : Params}
  {a : Anchors} {lo hi : Loc} {view : SpliceView} {c : Cut}

theorem anchor_lane (n : DisjointCoreFront.Neighbors x d a lo hi) :
    [lo,a.pivot,hi] ⊆ x.lane d := by
  obtain ⟨l,u,span⟩ := n.span
  intro v m
  rw [span]
  exact List.mem_append_right _ (by simp at m ⊢;tauto)

theorem direct_of_contact (graph : Graph x r h) (pad : TieBookWrapper.Padded I J)
    (cert : Certificate t J x) (chords : Chords x d) (n : DisjointCoreFront.Neighbors x d a lo hi)
    (mc : c ∈ x.cuts d) {k : Shortcut} (ev : c.symbolic.evalOption t = some k)
    {v : Loc} (m : v ∈ [lo,a.pivot,hi])
    (contact : (v.eval t).1 ∈ k.extent (upperClosure (J.side d).toFinset)) :
    c ∈ directCuts x lo a.pivot hi := by
  have dir := cert.directions d
  obtain ⟨l,r,left,right⟩ := cut_vertices graph dir pad.legal chords mc ev
  have lane := anchor_lane n
  have vert := vertex_of_lane dir.bare pad.legal (lane m)
  rw [k.extent_of_vertices left right] at contact
  have same {w : Loc} (mw : w.point ∈ (x.lane d).map Loc.point) (eq : v.eval t = w.eval t) :
      v.point = w.point := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp mw
    have ev : v.eval t = q.eval t := by simp only [Loc.eval,e];exact eq
    exact (congrArg Loc.point (List.inj_on_of_nodup_map (eval_simple pad cert)
      (inAll (lane m)) (inAll mq) ev)).trans e
  have ends := chord_points chords mc
  obtain ⟨west,east⟩ := edited_edges pad.legal cert n
  rcases contact.1.lt_or_eq with u|u
  · rcases contact.2.lt_or_eq with w|w
    · exact directCuts_strict graph dir lane mc ev ⟨v,m,(strict_iff_inside left right vert).mpr ⟨u,w⟩⟩
    have eq := same ends.2 ((upperVertex_x_injective vert right w).trans r)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    simp only [directCuts,Finset.mem_union,Option.mem_toFinset]
    rcases m with rfl|rfl|rfl
    · exact .inl (.inl (wing_tip graph dir pad.legal chords mc false (lane (by simp)) eq))
    · simp only [Loc.eval,eq] at west
      exact .inl (.inl (wing_strict false (prev_linked graph dir pad.legal chords mc (lane (by simp)) west)))
    simp only [Loc.eval,eq] at east
    exact .inl (.inr (prev_linked graph dir pad.legal chords mc (lane (by simp)) east))
  have eq := same ends.1 ((upperVertex_x_injective left vert u).symm.trans l)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  simp only [directCuts,Finset.mem_union,Option.mem_toFinset]
  rcases m with rfl|rfl|rfl
  · simp only [Loc.eval,eq] at west
    exact .inl (.inr (next_linked graph dir pad.legal chords mc (lane (by simp)) west))
  · simp only [Loc.eval,eq] at east
    exact .inr (wing_strict true (next_linked graph dir pad.legal chords mc (lane (by simp)) east))
  exact .inr (wing_tip graph dir pad.legal chords mc true (lane (by simp)) eq)

theorem cutsNear_subset (graph : Graph x r h) (pad : TieBookWrapper.Padded I J)
    (cert : Certificate t J x) (chords : Chords x d) (n : DisjointCoreFront.Neighbors x d a lo hi)
    (left : view.leftEnd = some (lo.eval t)) (old : view.old = a.pivot.eval t)
    (right : view.rightEnd = some (hi.eval t)) :
    cutsNear x t J d view ⊆ directCuts x lo a.pivot hi := by
  intro c mc
  obtain ⟨mc,k,mk,ev⟩ := Finset.mem_filter.mp mc
  obtain ⟨y,my,mem⟩ := (Finset.mem_filter.mp mk).2
  have at_ := @direct_of_contact x r h d I J t a lo hi c graph pad cert chords n
    (List.mem_toFinset.mp mc) k ev
  simp [SpliceView.anchors,left,right,old] at my
  rcases my with rfl|rfl|rfl
  · exact @at_ a.pivot (by simp) mem
  · exact @at_ lo (by simp) mem
  exact @at_ hi (by simp) mem

end DCH.Unified.Merger.DisjointCoreWindow

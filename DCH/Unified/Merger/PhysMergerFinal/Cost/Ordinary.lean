module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Path
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open DCH.Merger DCH.Merger.Physical.BridgeCode
open BypassTable Overlay Set
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


/-- A newly requested edge can coincide with an old mixed edge if the
edited point was a start vertex of the old search. Retain this case
alongside the two ways a contact can disappear. -/
def covered (I : Inputs) (g : Bool) (p : Point) (edge : Point × Point) (q : Point) :=
  q∉upperClosure (I.side (!g)).toFinset ∧ ∃ x y : Point, Adjacent (upperVertices I.points) x y ∧
    q.1∈Ioo x.1 y.1 ∧ Mixed (I.side g).toFinset (I.side (!g)).toFinset x y ∧
    (x=p ∨ y=p ∨ (x,y) = edge)

theorem ordinary_charge {I : Inputs} {d p L} (legal : LegalReplace I d p L)
    (before : GeneralPosition I.points)
    (g : Bool) (oldSel newSel : Finset Point) (csp : ℕ) {z l r : Point}
    (pv : z∈upperVertices (I.side g).toFinset) (distinct : z∉I.side (!g)) (still : z∈(I.replace d p L).side g)
    (outer : z∉upperClosure ((I.replace d p L).side (!g)).toFinset)
    (edge : Adjacent (upperVertices (I.replace d p L).points) l r)
    (under : z.1∈Ioo l.1 r.1) :
    let J := I.replace d p L
    (phase (J.side g).toFinset (J.side (!g)).toFinset newSel z).credit csp+1 ≤
      (phase (I.side g).toFinset (I.side (!g)).toFinset oldSel z).credit csp ∨
    (z∉upperClosure (I.side (!g)).toFinset ∧ ∃ x y : Point,Adjacent (upperVertices I.points) x y ∧
      z.1∈Ioo x.1 y.1 ∧ Overlay.Mixed (I.side g).toFinset (I.side (!g)).toFinset x y ∧ (x=p ∨ y=p ∨ (x,y) = (l,r))) := by
  let J := I.replace d p L
  have c := ordinary_arc_charge oldSel newSel csp (side_union I g ▸ before) pv
    (fun m => distinct (List.mem_toFinset.mp m)) (List.mem_toFinset.mpr still) outer
    (show upperClosure ((J.side g).toFinset∪(J.side (!g)).toFinset : Finset Point) ⊆ _ by rw [side_union,side_union];exact legal.union_shrinks)
    (side_union J g ▸ edge) under
  rcases c with paid|⟨out,x,y,old,within,mixed,damage⟩
  · exact .inl paid
  · rw [side_union] at old damage
    refine .inr ⟨out,x,y,old,within,mixed,?_⟩
    rcases damage with lost|lost|same
    · exact .inl (by_contra (fun ne => lost (retains_input (upperVertices_subset _ old.1) ne)))
    · exact .inr (.inl (by_contra (fun ne => lost (retains_input (upperVertices_subset _ old.2.1) ne))))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact .inr (.inr rfl)

variable {I : Inputs} {d : Bool} {pivot : Point} {fresh : List Point}
local notation "J" => I.replace d pivot fresh

/-- Fresh points, credit decreases, old mixed arcs or saved jumps. -/
theorem Pass.replacement_departures (ok : I.Legal) (legal : LegalReplace I d pivot fresh)
    (gp : GeneralPosition I.points)
    (dis : exclusive I) (rev : Bool) (oldSel newSel : Finset Point) (csp : ℕ) {e a b L R l r q}
    (origin : Pass e ((J).side rev).toFinset ((J).side (!rev)).toFinset a b
      (savedLookups ((J).side rev).toFinset ((J).side (!rev)).toFinset a b L R))
    (event : BridgeEvent ((J).side rev).toFinset ((J).side (!rev)).toFinset l r a b)
    (edge : Adjacent (upperVertices (J).points) l r)
    (ls : l∈(J).side rev) (rt : r∈(J).side (!rev)) (finish : e.finish=(l,r)) (moved : q∈e.departed) :
    q∈fresh ∨ ∃ g, q∈(J).side g ∧
      (departureCredit I J g oldSel newSel csp q ∨ covered I g pivot (l,r) q ∨
        onSaved (if g=rev then savedPairs L else savedPairs R) q) := by
  have exc (g : Bool) (mem : q∈I.side g) : q∉I.side (!g) := by
    cases g
    · exact fun h => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr mem) (List.mem_toFinset.mpr h)
    · exact fun h => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr mem)
  have ordinary (g : Bool) (vs : q∈upperVertices ((J).side g).toFinset) (span : q.1∈Ioo l.1 r.1)
      (outer : q∉upperClosure ((J).side (!g)).toFinset) :
      q∈fresh ∨ departureCredit I J g oldSel newSel csp q ∨ covered I g pivot (l,r) q := by
    have now := List.mem_toFinset.mp (upperVertices_subset _ vs)
    have prior : q∈I.side g ∨ q∈fresh := by
      cases d <;> cases g <;> first | exact Or.inl now | exact splice_mem_source pivot fresh _ now
    rcases prior with old|new_
    · have valid : q∈upperVertices (I.side g).toFinset := by
        cases g
        · exact mem_upperChain.mp (ok.1 ▸ old)
        · exact mem_upperChain.mp (ok.2 ▸ old)
      exact Or.inr (ordinary_charge legal gp g oldSel newSel csp valid (exc g old) now outer edge span)
    · exact Or.inl new_
  rcases origin.departures event (side_union J rev ▸ edge) (List.mem_toFinset.mpr ls) (List.mem_toFinset.mpr rt) finish moved with
    ⟨vs,loc⟩|⟨vs,loc⟩
  · have now := List.mem_toFinset.mp (upperVertices_subset _ vs)
    rcases loc with ⟨span,out⟩|saved
    · rcases ordinary rev vs span out with new_|paid|damaged
      · exact .inl new_
      · exact .inr ⟨rev,now,.inl paid⟩
      · exact .inr ⟨rev,now,.inr (.inl damaged)⟩
    · exact .inr ⟨rev,now,.inr (.inr (by simpa using saved))⟩
  · have now := List.mem_toFinset.mp (upperVertices_subset _ vs)
    rcases loc with ⟨span,out⟩|saved
    · rcases ordinary (!rev) vs span (by simpa using out) with new_|paid|damaged
      · exact .inl new_
      · exact .inr ⟨!rev,now,.inl paid⟩
      · exact .inr ⟨!rev,now,.inr (.inl damaged)⟩
    · exact .inr ⟨!rev,now,.inr (.inr (by cases rev <;> exact saved))⟩


end DCH.Unified.Merger.PhysMergerFinal.Cost

module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingSelect
public import DCH.Unified.Merger.PhysMergerFinal.CrossingQuery
import Mathlib.Tactic

/-! With no replacements, the two edges incident to the removed vertex
are replaced by a single chord. An old equality disappears exactly when
one of its two outer references is the saved pivot cache. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace FindCrossing

variable {S V T : Finset Point} {H : Finset Shortcut} {g j u v : Point}
  {view : SpliceView}

private theorem off_vertices (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (e : EdgeEquality S V H) : e.point ∉ V := by
  intro mem
  have height := e.height
  rw [edge_roof e.edge ⟨e.column.1.le,e.column.2.le⟩] at height
  have on : OnLine (joinLine e.l e.r) e.point := by
    dsimp [OnLine,joinLine,dual]
    unfold edgeHeight at height
    linarith
  have left := upperVertices_subset _ e.edge.1
  have right := upperVertices_subset _ e.edge.2.1
  rcases gp.triples _ e.l (Finset.mem_union_left _ left) e.r (Finset.mem_union_left _ right)
    e.point (Finset.mem_union_right _ mem) (onLine_join_left ..)
    (onLine_join_right e.edge.2.2.1.ne) on with eq|eq|eq
  · exact e.edge.2.2.1.ne (congrArg Prod.fst eq)
  · exact Finset.disjoint_left.mp dis left (eq ▸ mem)
  exact Finset.disjoint_left.mp dis right (eq ▸ mem)

private theorem above_segment {p y : Point} (hi : edgeHeight g j y.1 < y.2)
    (on_ : edgeHeight g j u.1 = u.2) (segment_ : p ∈ segment ℝ y u) (ne : p ≠ u) :
    edgeHeight g j p.1 < p.2 := by
  obtain ⟨a,b,ha,_,sum,eq⟩ := segment_
  have pos : 0 < a := by
    refine ha.lt_of_ne ?_
    intro bad
    rw [←bad,zero_add] at sum
    rw [←bad,sum,zero_smul,zero_add,one_smul] at eq
    exact ne eq.symm
  have step := mul_pos pos (sub_pos.mpr hi)
  rw [←eq]
  change edgeHeight g j (a*y.1+b*u.1) < a*y.2+b*u.2
  unfold edgeHeight at step on_ ⊢
  linear_combination step + b * on_ - (g.2 - edgeSlope g j * g.1) * sum

private theorem before_eq {x : Point}
    (a : Adjacent (upperVertices V) u x) (b : Adjacent (upperVertices V) v x) : u = v :=
  upperVertex_x_injective a.1 b.1 (le_antisymm
    (le_of_not_gt fun h => a.2.2.1.not_ge (b.2.2.2 _ a.1 h))
    (le_of_not_gt fun h => b.2.2.1.not_ge (a.2.2.2 _ b.1 h)))

private theorem after_eq {x : Point}
    (a : Adjacent (upperVertices V) x u) (b : Adjacent (upperVertices V) x v) : u = v :=
  upperVertex_x_injective a.2.1 b.2.1
    (le_antisymm (a.2.2.2 _ b.2.1 b.2.2.1) (b.2.2.2 _ a.2.1 a.2.2.1))

theorem lost_iff (edit : view.Valid V T) (left : view.leftEnd = some g)
    (right : view.rightEnd = some j) (empty : view.fresh = [])
    (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (e : EdgeEquality S V H) (edge : Adjacent (upperVertices V) u v)
    (on_ : e.point ∈ segment ℝ u v) :
    e.point ∉ upperClosure T ↔ u = view.old ∨ v = view.old := by
  constructor
  · intro lost
    have stays (a : Point) (ma : a ∈ upperVertices V) (ne : a ≠ view.old) :
        a ∈ upperClosure T := by
      have old := (edit.before.vertices a).mpr ma
      apply And.left ((edit.after.vertices a).mp ?_)
      simp only [SpliceView.oldList,List.mem_append,List.mem_singleton,ne] at old
      simp only [SpliceView.newList,List.mem_append]
      tauto
    by_contra! no
    exact lost ((convex_upperClosure T).segment_subset (stays _ edge.1 no.1)
      (stays _ edge.2.1 no.2) on_)
  have next : BaseChain T (view.prefixPart ++ g :: j :: view.suffixPart) := by
    simpa [SpliceView.newList,left,right,empty,List.append_assoc] using edit.after
  have chord : Adjacent (upperVertices T) g j := (links_valid next).next_ok
  have lo := edit.old_left_link left
  have hi := edit.old_right_link right
  have top := upperVertex_strictly_above_chord edit.old_vertex lo.1.1 hi.2.1.1
    lo.2.2.1 hi.2.2.1
  intro contact mem
  apply (upperEdge_support chord _ mem).not_gt
  have distinct (x : Point) (m : x ∈ upperVertices V) : e.point ≠ x :=
    fun eq => off_vertices gp dis e (eq.symm ▸ upperVertices_subset _ m)
  rcases contact with rfl|rfl
  · obtain rfl := after_eq edge hi
    exact above_segment top (Edge.on_right (e:=⟨g,v⟩) (.inl chord.2.2.1)).2.symm
      on_ (distinct _ edge.2.1)
  obtain rfl := before_eq edge lo
  rw [segment_symm] at on_
  exact above_segment top (by simp [edgeHeight]) on_ (distinct _ edge.1)

def Incident (z : SiteData) (i : ℕ) :=
  ∃ line ∈ z.lo.line, line.a.cache = i ∨ line.b.cache = i

end FindCrossing

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}

theorem Work.pivot_key (w : Work r I J K G u b flip p xs h f s out)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ v ∈ w.x.lane b,
      v.cache = w.a.pivot.cache ↔ v.eval τ = TieBookWrapper.winner τ I K p := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have m := anchor_lane post.near (show w.a.pivot ∈ [w.lo,w.a.pivot,w.hi] by simp)
  filter_upwards [post.logical.cert,TieBookWrapper.padded post.logical.legal K] with τ cert pad
  have point : w.a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
    rw [Loc.eval,post.point edit,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  have unique : ((w.x.lane b).map (Loc.eval τ)).Nodup := by
    rw [(cert.directions b).source,pad.legal.side_canonical]
    exact (upperChain_increasing _).imp fun h eq => h.ne (congrArg Prod.fst eq)
  intro v mv
  rw [←point]
  exact ⟨fun eq => congrArg _ (List.inj_on_of_nodup_map nd.2.1.1.1.2.1
    (inAll mv) (inAll m) eq),fun eq => congrArg _ (List.inj_on_of_nodup_map unique mv m eq)⟩

theorem Work.lost_iff_incident (w : Work r I J K G u b false p [] h f s out)
    (edit : PerturbedEdit I K b p [] J G false) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let V := ((painted τ I K).side b).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := w.x.family τ b
      ∀ z ∈ stream false w.hist, ∀ e : EdgeEquality S V H, z.lo.matches τ false (.equality e) →
        (e.point ∉ upperClosure T ↔ FindCrossing.Incident z w.a.pivot.cache) := by
  filter_upwards [w.ordered,w.pivot_key edit,w.outer_edge] with τ ready key outer
  obtain ⟨input,_⟩ := ready
  intro S V T H z mem e at_
  obtain ⟨line,m,left,right,adj,pt⟩ := outer z mem false e at_
  have eq : z.lo.line = some line := m
  have empty : input.view.fresh = [] := input.fresh
  rw [FindCrossing.lost_iff input.fr.edit input.fr.left input.fr.right empty
    input.fr.oldGP input.fr.oldDis e adj pt,input.old,←key _ left,←key _ right]
  unfold FindCrossing.Incident
  rw [eq]
  simp

theorem Work.singleton_incident (w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out) :
    ∃ z ∈ stream false w.hist, z.lo.kind = .equality ∧
      FindCrossing.Incident z w.a.pivot.cache := by
  obtain ⟨_,⟨z,mem,e,low,bad,_⟩,classify⟩ :=
    (w.singleton_lost.and (w.lost_iff_incident (single_delete p))).exists
  exact ⟨z,mem,low.1,(classify z mem e low).mp bad⟩

end DCH.Unified.Merger.PhysMergerFinal.Start

module

public import DCH.Merger.Machine.BridgeNative
public import DCH.Merger.Machine.BridgeChanged

/-! Locate actual movements of the pointer-machine walk. Each moved
input is either on the ordinary outside arc strictly inside the final
edge, or on a bypass from the stored table for its own chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable
open scoped Classical

private theorem between {U} (A : SearchChain U) {i j k : ℕ}
    (hi : i < A.length) (hj : j < A.length) (hk : k < A.length) (span : i ∈ uIcc j k) :
    (A.node i).point.1 ∈ uIcc (A.node j).point.1 (A.node k).point.1 := by
  have mono (v w : ℕ) (vlen : v<A.length) (wlen : w<A.length) (ord : v≤w) :
      (A.node v).point.1≤(A.node w).point.1 := by
    rcases ord.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact ((A.ordered v vlen w wlen).mp lt).le
  rcases le_total j k with le|le
  · rw [uIcc_of_le le] at span
    exact (uIcc_of_le (mono j k hj hk le)) ▸ ⟨mono j i hj hi span.1,mono i k hi hk span.2⟩
  · rw [uIcc_of_ge le] at span
    exact (uIcc_of_ge (mono k j hk hj le)) ▸ ⟨mono k i hk hi span.1,mono i j hi hj span.2⟩

/-- No walk departs from the target index on the moving chain, even if a
previous bypass overshot it. -/
theorem departure_ne_goal (e : ExecutedSearch) (axis : Bool) {i : ℕ} (moved : (axis,i)∈e.result.departures) :
    i≠(if axis then e.gj else e.gi) := by
  apply DirectedBypass.search_departures_invariant e.A e.B e.left e.right e.jumps axis e.goal e.valid
    (fun _ => True) (fun j => j≠(if axis then e.gj else e.gi)) trivial _ e.result_spec.1 i moved
  intro w _ _ _ d toward
  exact ⟨trivial,by cases d <;> first | exact toward.ne | exact toward.ne'⟩

def onSaved (P : Finset (Point × Point)) (q : Point) : Prop :=
  ∃ k∈P, q.1 ∈ uIcc k.1.1 k.2.1

private theorem on_restricted {U} (A : SearchChain U) {P i} (hi : i<A.length)
    (on : ∃ k∈restrictPairs A P, i∈uIcc k.1 k.2) : onSaved P (A.node i).point := by
  obtain ⟨⟨v,w⟩,has,span⟩ := on
  obtain ⟨hv,hw,hp⟩ := (mem_restrictPairs A).mp has
  exact ⟨_,hp,between A hi hv hw span⟩

/-- For each departed point the actual stored table localizes every
exception to the ordinary-arc charge, including after an overshoot. -/
theorem Origin.departures {e S T a b L R l r}
    (origin : Origin e S T a b (savedLookups S T a b L R))
    (event : BridgeEvent S T l r a b) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (finish : e.finish=(l,r)) {q} (moved : q∈e.departed) :
    (q∈upperVertices S ∧ ((q.1∈Ioo l.1 r.1 ∧ q∉upperClosure T) ∨ onSaved (savedPairs L) q)) ∨
    (q∈upperVertices T ∧ ((q.1∈Ioo l.1 r.1 ∧ q∉upperClosure S) ∨ onSaved (savedPairs R) q)) := by
  obtain ⟨⟨p,rfl⟩,tipL,tipR⟩ := origin
  let e := p.execution (savedLookups S T a b L R)
  change e.finish=(l,r) at finish
  have lgoal : (e.A.node e.gi).point=l := congrArg Prod.fst finish
  have rgoal : (e.B.node e.gj).point=r := congrArg Prod.snd finish
  have lv : e.gi<e.A.length := e.valid.2.1.2.trans_le e.valid.2.2.1
  have rv : e.gj<e.B.length := e.valid.2.2.2.2.1.2.trans_le e.valid.2.2.2.2.2
  obtain ⟨_,_,la,ab,br,_,_⟩ := event.sources edge ls rt
  obtain ⟨⟨axis,i⟩,hm,rfl⟩ := List.mem_map.mp moved
  change (axis,i)∈e.result.departures at hm
  have inside := e.result_spec.2.initial _ hm
  have ne := departure_ne_goal e axis hm
  cases axis
  · have hi := inside.2.trans_le e.valid.2.2.1
    have member : (e.A.node i).point∈upperVertices S := by
      have h := upperVertices_subset _ (e.A.valid i hi).vertex
      change _ ∈ (cutL S a).toFinset at h
      exact mem_upperChain.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1
    refine Or.inl ⟨member,?_⟩
    have loc := departure_span_or_jump e.A e.B e.left e.right e.jumps false
      (restrictPairs e.A (savedPairs L)) rfl e.goal e.valid e.result_spec.1 i hm
    rcases loc with span|jump
    · change i∈uIcc e.start.left.atIndex e.gi at span
      have ord := (uIcc_of_ge e.facing.1) ▸ span
      have strict := (e.A.ordered _ lv _ hi).mp (lt_of_le_of_ne ord.1 (Ne.symm ne))
      have source := between e.A hi (e.valid.1.2.trans_le e.valid.2.2.1) lv span
      change ((chainL S a).node i).point.1∈uIcc ((chainL S a).node ((chainL S a).length-1)).point.1 (e.A.node e.gi).point.1 at source
      rw [tipL,lgoal,uIcc_of_ge la] at source
      rw [lgoal] at strict
      exact Or.inl ⟨⟨strict,source.2.trans_lt (ab.trans_le br)⟩,(event.arc_outside edge ls rt).1 member source⟩
    · exact Or.inr (on_restricted e.A hi jump)
  · have hi := inside.2.trans_le e.valid.2.2.2.2.2
    have member : (e.B.node i).point∈upperVertices T := by
      have h := upperVertices_subset _ (e.B.valid i hi).vertex
      change _ ∈ (cutR T b).toFinset at h
      exact mem_upperChain.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1
    refine Or.inr ⟨member,?_⟩
    have loc := departure_span_or_jump e.A e.B e.left e.right e.jumps true
      (restrictPairs e.B (savedPairs R)) rfl e.goal e.valid e.result_spec.1 i hm
    rcases loc with span|jump
    · change i∈uIcc e.start.right.atIndex e.gj at span
      have ord := (uIcc_of_le e.facing.2) ▸ span
      have strict := (e.B.ordered _ hi _ rv).mp (lt_of_le_of_ne ord.2 ne)
      have source := between e.B hi (e.valid.2.2.2.1.2.trans_le e.valid.2.2.2.2.2) rv span
      change ((chainR T b).node i).point.1∈uIcc ((chainR T b).node 0).point.1 (e.B.node e.gj).point.1 at source
      rw [tipR,rgoal,uIcc_of_le br] at source
      rw [rgoal] at strict
      exact Or.inl ⟨⟨(la.trans_lt ab).trans_le source.1,strict⟩,(event.arc_outside edge ls rt).2 member source⟩
    · exact Or.inr (on_restricted e.B hi jump)

theorem splice_mem_source (p : Point) (L : List Point) (xs : List Point) {q} (mem : q∈splice p L xs) :
    q∈xs ∨ q∈L := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : a=p
    · rcases List.mem_append.mp (show q∈L++xs by simpa [splice,eq] using mem) with inL|tail
      · exact .inr inL
      · exact .inl (List.mem_cons_of_mem _ tail)
    · rcases List.mem_cons.mp (show q∈a::splice p L xs by simpa [splice,eq] using mem) with rfl|later
      · exact .inl List.mem_cons_self
      · exact (ih later).imp_left (List.mem_cons_of_mem a)

def departureCredit (I J : Inputs) (g : Bool) (oldSel newSel : Finset Point) (csp : ℕ) (q : Point) : Prop :=
  (phase ((J).side g).toFinset ((J).side (!g)).toFinset newSel q).credit csp + 1 ≤
    (phase (I.side g).toFinset (I.side (!g)).toFinset oldSel q).credit csp

def underRemoved (I : Inputs) (g : Bool) (p q : Point) : Prop :=
  q∉upperClosure (I.side (!g)).toFinset ∧ ∃ x y : Point, Adjacent (upperVertices I.points) x y ∧
    q.1∈Ioo x.1 y.1 ∧ Overlay.Mixed (I.side g).toFinset (I.side (!g)).toFinset x y ∧ (x=p ∨ y=p)

variable {I : Inputs} {d : Bool} {pivot : Point} {fresh pre post : List Point}
local notation "J" => I.replace d pivot fresh

/-- For every real machine departure in a changed edge search, either a
fresh input pays, an old phase releases one unit, a removed bridge covers
its column, or it is on a physically saved bypass of its own chain. -/
theorem Origin.replacement_departures (ok : I.Legal) (legal : LegalReplace I d pivot fresh)
    (gone : pivot∉(J).points) (cut : I.visible=pre++pivot::post) (gp : GeneralPosition I.points)
    (dis : exclusive I) (rev : Bool) (oldSel newSel : Finset Point) (csp : ℕ) {e a b L R l r q}
    (origin : Origin e ((J).side rev).toFinset ((J).side (!rev)).toFinset a b
      (savedLookups ((J).side rev).toFinset ((J).side (!rev)).toFinset a b L R))
    (event : BridgeEvent ((J).side rev).toFinset ((J).side (!rev)).toFinset l r a b)
    (edge : Adjacent (upperVertices (J).points) l r) (target : r∈editedEnds I J post)
    (ls : l∈(J).side rev) (rt : r∈(J).side (!rev)) (finish : e.finish=(l,r)) (moved : q∈e.departed) :
    q∈fresh ∨ ∃ g, q∈(J).side g ∧
      (departureCredit I J g oldSel newSel csp q ∨ underRemoved I g pivot q ∨
        onSaved (if g=rev then savedPairs L else savedPairs R) q) := by
  have exc (g : Bool) (mem : q∈I.side g) : q∉I.side (!g) := by
    cases g
    · exact fun h => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr mem) (List.mem_toFinset.mpr h)
    · exact fun h => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr mem)
  have ordinary (g : Bool) (vs : q∈upperVertices ((J).side g).toFinset) (span : q.1∈Ioo l.1 r.1)
      (outer : q∉upperClosure ((J).side (!g)).toFinset) :
      q∈fresh ∨ departureCredit I J g oldSel newSel csp q ∨ underRemoved I g pivot q := by
    have now := List.mem_toFinset.mp (upperVertices_subset _ vs)
    have prior : q∈I.side g ∨ q∈fresh := by
      cases d <;> cases g <;> first | exact Or.inl now | exact splice_mem_source pivot fresh _ now
    rcases prior with old|new_
    · have valid : q∈upperVertices (I.side g).toFinset := by
        cases g
        · exact mem_upperChain.mp (ok.1 ▸ old)
        · exact mem_upperChain.mp (ok.2 ▸ old)
      exact Or.inr (local_ordinary_charge legal gone cut gp g oldSel newSel csp valid (exc g old) now outer edge target span)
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

end DCH.Merger.Physical.BridgeCode

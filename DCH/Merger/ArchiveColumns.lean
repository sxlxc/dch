module

public import DCH.Merger.ReestablishReverseWing
public import DCH.Merger.SecondPhaseExpenses
public import DCH.Merger.TaggedEvents

/-! Count distinct source vertices and finite crossings on a slab.
The half-open convention charges a shared endpoint to the cell on its left. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ArchiveSpace
open Set Overlay OracleArray TreeSplitter Historical
open scoped Classical
variable {S V R : Finset Point} {G K : Finset Shortcut} {l x r : ℝ}

def columns (R : Finset Point) (l r : ℝ) := (R.filter fun u => u.1∈Ioc l r).card

theorem split (R : Finset Point) (l x r : ℝ) (a : l≤x) (b : x≤r) :
    columns R l x + columns R x r = columns R l r := by
  have dis : Disjoint (R.filter fun u => u.1∈Ioc l x) (R.filter fun u => u.1∈Ioc x r) :=
    Finset.disjoint_left.mpr fun _ i j => (Finset.mem_filter.mp j).2.1.not_ge (Finset.mem_filter.mp i).2.2
  unfold columns
  rw [←Finset.card_union_of_disjoint dis]
  congr 1
  ext z
  simp only [Finset.mem_filter,Finset.mem_union,mem_Ioc]
  rcases le_or_gt z.1 x with h | h
  · exact ⟨fun h => h.elim (fun h => ⟨h.1,h.2.1,h.2.2.trans b⟩) (fun h => ⟨h.1,a.trans_lt h.2.1,h.2.2⟩),
      fun m => .inl ⟨m.1,m.2.1,h⟩⟩
  · exact ⟨fun h => h.elim (fun h => ⟨h.1,h.2.1,h.2.2.trans b⟩) (fun h => ⟨h.1,a.trans_lt h.2.1,h.2.2⟩),
      fun m => .inr ⟨m.1,h,m.2.2⟩⟩

theorem occupied {q : Point} (m : q∈R) (w : l<q.1) : 1≤columns R l q.1 :=
  Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨m,w,le_rfl⟩⟩

private theorem upper_nodup (S : Finset Point) : (UpperChain S).Nodup :=
  (upperChain_increasing S).imp (fun a eq => a.ne (congrArg Prod.fst eq))

private theorem upper_count (S : Finset Point) : (UpperChain S).length≤S.card := by
  rw [←List.toFinset_card_of_nodup (upper_nodup S)]
  exact Finset.card_le_card fun v hv => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp hv))

theorem rows_bound (cover : S⊆R) {p q : Point} {s : Slice (SiteInput S)}
    (rows : SliceRows p q s) : s.size≤columns R p.1 q.1+2 := by
  apply rows.size_columns.trans
  apply (closed_open_columns _ (upperChain_increasing S) _ _).trans
  apply Nat.add_le_add_right
  rw [openColumns,List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((upper_nodup S).filter _)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨m,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
  exact Finset.mem_filter.mpr ⟨cover (upperVertices_subset _ (mem_upperChain.mp m)),Ioo_subset_Ioc_self (of_decide_eq_true h)⟩

def support (S V : Finset Point) := S ∪ V ∪ ((finiteEvents (UpperChain S) (UpperChain V)).map Tagged.point).toFinset

theorem support_size (S V : Finset Point) : (support S V).card≤2*(S.card+V.card) := by
  obtain ⟨first,second⟩ := meetings_linear (UpperChain S) (UpperChain V)
  apply (Finset.card_union_le ..).trans
  apply (Nat.add_le_add (Finset.card_union_le ..) (List.toFinset_card_le ..)).trans
  rw [List.length_map,finiteEvents,List.length_map,two_mul]
  exact Nat.add_le_add_left ((first.trans second).trans (Nat.add_le_add (upper_count S) (upper_count V))) _

def Encloses (R S V : Finset Point) (l r : ℝ) (G : Finset Shortcut) :=
  ∀q : SiteEnd S V G,q.point.1∈Icc l r → q.point∈R

theorem enclosed (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V))
    (rev : ∀k∈K,k.Local (upperClosure V) (upperClosure S))
    (dom : ∀x∈Icc l r,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain V) x) :
    Encloses (support S V) S V l r G ∧ Encloses (support S V) V S l r K := by
  have crossing (q : Point) (m : q.1∈Icc l r) (s : q∈upperHull S) (v : q∈upperHull V) : q∈support S V := by
    obtain ⟨one,two⟩ := dom _ m
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨⟨q,.finite⟩,(finiteEvents_spec gp dis).mpr ⟨rfl,?_,?_⟩,rfl⟩
    · exact ((upperHull_iff_graph_or_ray q).mp s).resolve_right (fun ray => ray.2.1 one)
    · exact ((upperHull_iff_graph_or_ray q).mp v).resolve_right (fun ray => ray.2.1 two)
  constructor
  · rintro (a|e) m
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (upperVertices_subset _ a.rays.vertex))
    · exact crossing _ m e.front ((front_unchanged cuts e.inner).mp e.facing)
  · rintro (a|e) m
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (upperVertices_subset _ a.rays.vertex))
    · exact crossing _ m ((front_unchanged rev e.inner).mp e.facing) e.front

end DCH.Merger.ArchiveSpace

module

public import DCH.Parametric.CarryPopulation

/-! Projection of a complete physical primary execution to the witness
population. Only the secondary-side span and residency conditions are
left to the interval tree. All block checks follow from the operation. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer
open Kinetic Tournament BlockState IntervalTree.Ledger Finset
open scoped Classical

theorem slot_cover {σ rep depth} (w : Population) (s : Head (σ := σ) rep depth) :
    Covers w s.data.flatten ↔ ∀ B : Finset Point, B.Nonempty → (B ∈ w.blocks ↔ ∃ i ∈ s.ranks.flatten, (s.blocks.get i).lines=B) := by
  simp [Covers,Head.data]; grind

theorem erased_population {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s v : Epoch hs A j) (c : Cell (epochHeight j)) (i : Address) (cell : s.head.directory.cells i=some c) (live : c.live=true)
    (w : Population) (cover : Covers w s.head.data.flatten) (ranks : v.head.ranks=s.head.ranks)
    (fields : ∀ k, (v.head.blocks.get k).lines = if k=c.slot then (s.head.blocks.get c.slot).lines.erase c.line else (s.head.blocks.get k).lines) :
    let change := IntervalTree.Ledger.Change.erase (s.head.blocks.get c.slot).lines c.line
    w.Allows change ∧ Covers (w.after change) v.head.data.flatten := by
  let B := (s.head.blocks.get c.slot).lines
  have member : c.line ∈ B := (s.valid.2.2.points _ _).2 ⟨i,c,cell,rfl,live,rfl⟩
  have active : c.slot ∈ s.head.ranks.flatten := by
    by_contra! no
    have emp := s.valid.1.unused c.slot no
    have eq : B=∅ := by change (primary hs).lines (s.shadow.layer.blocks.get c.slot) = _; rw [emp,(primary hs).empty_set]
    exact notMem_empty _ (eq ▸ member)
  have before := (slot_cover ..).mp cover
  have old := (before B ⟨_,member⟩).mpr ⟨_,active,rfl⟩
  have sep := cover.disjoint hs s.valid.1.apart
  have distinct {k : Route (epochHeight j)} (hk : k ∈ s.head.ranks.flatten) (ne : k≠c.slot) :
      Disjoint (s.head.blocks.get k).lines B := by
    have list := s.valid.1.apart
    unfold Apart at list
    rw [flatten_rank,List.pairwise_map] at list
    have use (rs : List (Route (epochHeight j))) (pair : rs.Pairwise (fun a b => Disjoint (s.head.blocks.get a).lines (s.head.blocks.get b).lines))
        (kIn : k ∈ rs) (bIn : c.slot ∈ rs) : Disjoint (s.head.blocks.get k).lines B := by
      induction rs with
      | nil => simp at kIn
      | cons j rs ih =>
        obtain ⟨first,tail⟩ := List.pairwise_cons.mp pair
        rcases List.mem_cons.mp kIn with x|x <;> rcases List.mem_cons.mp bIn with y|y
        · exact (ne (x.trans y.symm)).elim
        · exact x ▸ first _ y
        · change Disjoint _ (s.head.blocks.get c.slot).lines; rw [y]; exact (first _ x).symm
        · exact ih tail x y
    exact use s.head.ranks.flatten list hk active
  refine ⟨⟨old,member,sep⟩,(slot_cover ..).mpr ?_⟩
  intro T nz
  change T ∈ insert (B.erase c.line) (w.blocks.erase B) ↔ _
  rw [ranks]
  constructor
  · intro m; rcases mem_insert.mp m with eq|m
    · exact ⟨c.slot,active,by rw [fields,ite_eq_left rfl]; exact eq.symm⟩
    · obtain ⟨ne,orig⟩ := mem_erase.mp m
      obtain ⟨k,hk,data⟩ := (before T nz).mp orig
      have outside : k≠c.slot := fun e => ne (data ▸ congrArg (fun r => (s.head.blocks.get r).lines) e)
      exact ⟨k,hk,by rw [fields,ite_eq_right outside,data]⟩
  · rintro ⟨k,hk,eq⟩
    rw [fields] at eq
    by_cases here : k=c.slot
    · simp only [here,ite_true] at eq; exact mem_insert.mpr (.inl eq.symm)
    · simp only [here,ite_false] at eq
      have diff : T≠B := by
        intro same
        have conflict := distinct hk here
        exact disjoint_left.mp conflict (eq.trans same ▸ member) member
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨diff,(before T nz).mpr ⟨_,hk,eq⟩⟩))

theorem call_population {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    {s v : Epoch hs A j} {cs ins d t} (step : Call hs A j s cs ins d t v) (w : Population)
    (cover : Covers w s.head.data.flatten) (geo : SpanLegal w cs) : w.Legal cs ∧ Covers (endPop w cs) v.head.data.flatten := by
  cases step with
  | insert s p i births cs fresh run geom lace =>
    exact inserted_population hs s.shadow s.count s.valid p fresh w cover ⟨v.head,i,births⟩ run cs lace geo
  | erase s c i cell alive hit fresh run geometry ranks sets =>
    have ⟨allow,post⟩ := erased_population s v c i cell alive w cover ranks sets
    exact ⟨⟨allow,trivial⟩,post⟩
  | place kept spans => exact ⟨⟨geo.1,trivial⟩,cover⟩

theorem run_population {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    {s v : Epoch hs A j} {cs ins d t} (run : Run hs A j s cs ins d t v) (w : Population)
    (cover : Covers w s.head.data.flatten) (geo : SpanLegal w cs) : w.Legal cs ∧ Covers (endPop w cs) v.head.data.flatten := by
  induction run generalizing w with
  | nil => exact ⟨trivial,cover⟩
  | @cons s u v cs tail ps more e d t cost first next ih =>
    obtain ⟨one,rest⟩ := (span_append ..).mp geo
    obtain ⟨legal,post⟩ := call_population first w cover one
    obtain ⟨good,done⟩ := ih (endPop w cs) post rest
    refine ⟨(legal_append ..).mpr ⟨legal,good⟩,?_⟩
    have associ (a b : List Mutation) (start : Population) : endPop start (a++b)=endPop (endPop start a) b := by
      induction a generalizing start with
      | nil => rfl
      | cons c cs ih => exact ih _
    rwa [associ]

theorem forced_of_spans {σ ops rep φ C H D j} (hs : Merger.Spec (σ := σ) ops rep φ C) (A : Instance H D)
    {v : Epoch hs A j} {cs ps d t} (run : Run hs A j (Epoch.start hs A j) cs ps d t v) (w : Population)
    (empty : w.blocks = ∅) (legal : SpanLegal w cs) (large : 256 ≤ j) (b : ℕ) :
    let stride := rankBudget j/(b+1)+1
    let es := compile stride (w.history cs)
    (es.map Event.cost).sum ≤ 2*ps.length*b+2*stride*d := by
  have start : Covers w (Epoch.start hs A j).head.data.flatten := by
    intro B _; change B ∈ w.blocks ↔ ∃ k ∈ ([] : List (Block _)), k.lines=B; simp [empty]
  exact forced_of_calls hs A run w empty (run_population run w start legal).1 large b

end DCH.Parametric.Outer

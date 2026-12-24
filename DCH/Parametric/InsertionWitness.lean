module

public import DCH.Parametric.CarryWitness
public import DCH.Parametric.AdditionStages

/-! The ghost update of a public insertion records its singleton and
exactly its actual sequence of ranked promotions, with no forced
secondary removals anywhere along the sequence. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

abbrev Tracked (s : Dynamic hs A hp point tag j) (w : Population) :=
  Tracks (g:=degree j) hp point tag s.index (s.outer.store.views s.outer.valid) w

theorem empty_tracked (base : ℕ) :
    ∃ w : Population, w.blocks=∅ ∧ Tracked (Dynamic.empty hs A hp point tag j base) w := by
  let s := Dynamic.empty hs A hp point tag j base
  obtain ⟨B,v,pub⟩ := s.staged.valid
  let w := snapshot (s.outer.store.views s.outer.valid) tag s.index B
  exact ⟨w,rfl,B,v,pub,⟨rfl,rfl,rfl⟩⟩

theorem insert_witness (s : Dynamic hs A hp point tag j) (p : Point) (big : 256≤j)
    (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p∉s.outer.epoch.lines) (ticket : point (tag p)=p)
    (w : Population) (start : Tracked s w) :
    let z := s.outer.add p big room fresh
    let out := (s.insert p big room fresh ticket).ret
    SecondaryCall.sumFails hp point tag j s.index (z.data.calls tag)=0 ∧
      ∃ cs, Laced z.data.primary.births cs ∧ SpanLegal w (.singleton p::cs) ∧ Tracked out (endPop w (.singleton p::cs)) := by
  let f := s.outer
  let vs := f.store.views f.valid
  let z := s.outer.add p big room fresh
  let g := degree j
  have arity : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨seed,line,issued,steps⟩ := add_stages f p big room fresh
  let pool := (Insert.insert p s.outer.epoch.lines).image tag
  have cov : covered vs=s.outer.epoch.lines := frame_covered _
  have sep : separate (seed::vs) := by
    apply List.pairwise_cons.mpr;refine ⟨?_,frame_separate f⟩
    intro v m;rw [line,disjoint_singleton_left]
    exact fun inc => fresh (cov ▸ mem_covered.mpr ⟨_,m,inc⟩)
  have tickets (q) (m : q∈Insert.insert p s.outer.epoch.lines) : point (tag q)=q :=
    (mem_insert.mp m).elim (fun e => e ▸ ticket) (s.tickets _)
  have ids : Admits point tag pool (seed::vs) := by
    intro v m q inc
    have live : q∈Insert.insert p s.outer.epoch.lines := by
      rcases List.mem_cons.mp m with rfl|old
      · exact mem_insert.mpr (.inl (mem_singleton.mp (line ▸ inc)))
      · exact mem_insert_of_mem (cov ▸ mem_covered.mpr ⟨_,old,inc⟩)
    exact ⟨tickets _ live,mem_image_of_mem _ live⟩
  have inj := ticket_inj tickets
  have prior : s.index.Within ((covered vs).image tag) := cov ▸ s.staged.scope
  have stage := s.staged.enlarge (image_mono tag (subset_insert p s.outer.epoch.lines))
  obtain ⟨zero,keep,span,geo,tracked⟩ := singleton_witness hp point tag s.index arity pos pool inj vs seed p line (cov ▸ fresh)
    prior (frame_separate f) sep ids stage w start
  let mid := (transact hp point tag g s.index [] seed.payloads).ret
  have midOK : Stage g hp point tag mid pool (payloads (seed::vs)) := by
    have start_ := stage_exchange arity hp point tag s.index pool inj vs [] [seed] stage (frame_separate f) sep
      (ids.part (fun _ m => List.mem_cons_of_mem _ m)) ids
    rwa [show payloads [seed]=seed.payloads from List.append_nil _] at start_
  obtain ⟨last,cs,lace,allowed,done⟩ := steps.witness hp point tag mid arity pos pool inj sep ids midOK _ tracked
  have born : reports none none z.data.singleton.born=seed.payloads := by rw [issued];rfl
  let first := (Change.singleton p)
  let place := Change.place keep span
  refine ⟨?_,place::cs,.place _ _ lace,⟨geo.1,geo.2.1,allowed⟩,?_⟩
  · change (tested hp point tag g s.index [] (reports none none z.data.singleton.born)).length+
      SecondaryCall.sumFails hp point tag j (transact hp point tag g s.index [] (reports none none z.data.singleton.born)).ret
        (z.data.joins.map (Promotion.call tag))=0
    rw [born,zero,List.length_nil,Nat.zero_add];exact last
  · change Tracks (g:=g) hp point tag (applyAdded hp point tag g s.index z.data).ret _ _
    rw [←z.data.applied hp point tag j s.index]
    change Tracks (g:=g) hp point tag
      (SecondaryCall.run hp point tag j (transact hp point tag g s.index [] (reports none none z.data.singleton.born)).ret _).ret _ _
    rw [born];exact done

end DCH.Parametric.Outer.Catalog.Dynamic

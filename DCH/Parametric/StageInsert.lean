module

public import DCH.Parametric.StageLayout

/-! A complete mutable-secondary insertion generated from the actual
outer catalog call: publish the entering singleton and then perform each
reported promotion, in order. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

theorem birth_origin {σ ops rep φ C dep} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Head rep dep) (g : ℕ)
    (p : Point) (z : Insertion rep dep) (raw : (s.insert hs g p).ret=some z) :
    z.births=(journal hs g 0 ((BlockState.primary hs).singleton p).ret (rankData s.blocks.get s.ranks)).steps := by
  let x := ((BlockState.primary hs).singleton p).ret
  have ⟨pEq,_,stepEq,_⟩ := readJournal_ok hs g 0 s.blocks x s.ranks
  dsimp only [x] at pEq stepEq
  cases pool : (plan g s.ranks).retired++s.free with
  | nil => simp [Head.insert,pEq,pool] at raw
  | cons r free =>
    simp only [Head.insert,pEq,pool,Option.some.injEq] at raw
    exact (congrArg Insertion.births raw).symm.trans stepEq

def applyAdded {σ rep V E dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ)
    (s : Mutable V) (z : Added (σ := σ) rep dep) : TimeM ℕ (Mutable V) :=
  let first := describe none none (z.singleton.born.map Piece.points)
  let born := transact hp point tag g s [] first.ret
  let next := publishAll hp point tag g born.ret z.joins
  ⟨next.ret,first.time+born.time+next.time+2⟩

theorem stage_insert {σ ops rep φ C H D j V E} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (p : Point) (large : 256≤j) (room : f.epoch.count+1≤2^(j+1)) (fresh : p ∉ f.epoch.lines)
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (pool : Finset ℕ) (inj : Set.InjOn point pool)
    (tickets : ∀ z ∈ insert p f.epoch.lines, point (tag z)=z ∧ tag z ∈ pool)
    (stage : Stage (degree j) hp point tag s pool (payloads (f.store.views f.valid))) :
    let result := f.add p large room fresh
    Stage (degree j) hp point tag (applyAdded hp point tag (degree j) s result.data).ret pool
      (payloads (result.after.store.views result.after.valid)) := by
  let g := degree j
  let h := rankBudget j
  let P := BlockState.primary hs
  let x := (P.singleton p).ret
  let q := plan g f.epoch.head.ranks
  let one := (build f.fresh h [p]).ret
  let leafline : x.lines={p} := P.leaf_set p
  have pos : 0<h := Nat.add_pos_left (by decide) _
  have arity : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales large).1
  obtain ⟨valid,seq,_,_,_,_⟩ := build_ok f.fresh h {p} pos [p] (single_chain p).symm
  let oneView : View h := ⟨x.lines,one.tree,leafline ▸ valid⟩
  let rows := f.store.views f.valid
  let result := f.add p large room fresh
  let out := result.data
  have known : covered rows=f.epoch.lines := frame_covered f
  have separate_ : separate (oneView::rows) := by
    refine List.pairwise_cons.mpr ⟨?_,frame_separate f⟩
    intro v m; change Disjoint x.lines v.lines; rw [leafline,Finset.disjoint_singleton_left]
    exact fun belongs => fresh (known ▸ mem_covered.mpr ⟨v,m,belongs⟩)
  have ids : Admits point tag pool (oneView::rows) := by
    intro r mr y my; rcases List.mem_cons.mp mr with rfl|old
    · have eq : y=p := Finset.mem_singleton.mp (leafline ▸ my)
      exact tickets _ (eq ▸ Finset.mem_insert_self ..)
    · exact tickets _ (Finset.mem_insert_of_mem (known ▸ mem_covered.mpr ⟨r,old,my⟩))
  let started := transact hp point tag g s [] (reports none none one.born)
  have startedOK : Stage g hp point tag started.ret pool (payloads (oneView::rows)) := by
    have made := stage_exchange arity hp point tag s pool inj rows [] [oneView] stage (frame_separate f) separate_
      (ids.part (fun _ m => List.mem_cons_of_mem _ m)) ids
    change Stage g hp point tag (transact hp point tag g s [] (reports none none one.born)).ret pool _
    rw [←seq]; simpa only [payloads,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,reportHandles,oneView,View.payloads,one] using made
  let data := rankData f.epoch.head.blocks.get f.epoch.head.ranks
  let jn := (journal hs g 0 x data).steps
  let pub := publish h f.chunks one.next one.tree f.epoch.head.ranks jn
  obtain ⟨vrep,advanced⟩ := gather_stage hs hp point tag pool inj g arity pos f.chunks f.epoch.head.blocks f.valid
    one.next 0 one.tree x oneView.valid f.epoch.head.ranks started.ret separate_ ids startedOK
  obtain ⟨raw,_,singleton,joins,_⟩ := add_origin hs f.store g h p out result.returned
  have js : out.primary.births=jn := birth_origin hs f.epoch.head g p out.primary raw
  have born : out.singleton=one := singleton
  have journey : out.joins=pub.changes := by change out.joins=(publish h f.chunks one.next one.tree f.epoch.head.ranks jn).changes; rwa [←js]
  have layout := add_layout hs f.store g h p out result.returned f.epoch.valid.1.distinct
  change out.store.head.ranks.flatten.map out.store.chunks.get =
    (publish h f.chunks one.next one.tree f.epoch.head.ranks out.primary.births).tree::(q.first++q.tail.flatten).map f.chunks.get at layout
  rw [js] at layout
  change Stage g hp point tag (publishAll hp point tag g (transact hp point tag g s [] (reports none none out.singleton.born)).ret out.joins).ret pool _
  rw [born,journey,store_payloads result.after.store result.after.valid,←result.updated]
  rw [show result.data=out from rfl,layout]
  rw [payload_trees] at advanced
  simpa only [List.map_cons,List.map_map,Function.comp_def] using advanced

end DCH.Parametric.Outer.Catalog

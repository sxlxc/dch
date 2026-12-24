module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSegment
import Mathlib.Tactic

/-! Overlapping caches are harmless. The second pass reads locator backlinks at field six while the first pass stamps field seven. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

variable {l t : Segment} {P : ℕ → Prop} {v : Loc} {line : Line}

structure Apart (l t : Segment) : Prop where
  rows : ∀ z ∈ t.fresh, ∀ i ∈ z.ids, Outside l i
  anchors : ∀ z ∈ t.fresh, ∀ i ∈ Anchor.siteRows z, Unwritten l i

structure Move (h g : Heap) (z : SiteData) : Prop where
  keys : g.keys = h.keys
  read : ∀ i ∈ z.ids, g.lookup i = h.lookup i
  sixth : ∀ i w, Read h i 6 w → Read g i 6 w

theorem Move.origin (a : Move h g z) (v_ : Origin M h v) : Origin M g v :=
  ⟨a.sixth _ _ v_.ptr,by rw [←Finmap.mem_keys,a.keys,Finmap.mem_keys];exact v_.live,
    v_.active,v_.edge,v_.stable⟩

theorem Move.target (a : Move h g z) (m : line.addr ∈ z.ids) (t : Target M h line) :
    Target M g line := by
  refine ⟨(a.read _ m).trans t.cell,t.stable,?_⟩
  intro hit
  have dest := t.dest hit
  cases eq : line.route <;> rw [eq] at dest
  · obtain ⟨v,mv,rd,off,org⟩ := dest
    exact ⟨v,mv,a.sixth _ _ rd,off,a.origin org⟩
  exact ⟨by rw [←Finmap.mem_keys,a.keys,Finmap.mem_keys];exact dest.1,dest.2⟩

theorem Move.endpoint (a : Move h g z) (e : Endpoint M h z d) : Endpoint M g z d := by
  obtain ⟨r,lk,f⟩ := e.ptr
  have md : (z.endAt d).addr ∈ z.ids := by cases d <;> simp [SiteData.ids,SiteData.endAt]
  refine ⟨⟨_,(a.read _ (by simp [SiteData.ids])).trans lk,f⟩,e.stable,(a.read _ md).trans e.bound,
    e.off,?_⟩
  intro p
  obtain ⟨org,u,mu,hit⟩ := e.ready p
  refine ⟨a.origin org,u,mu,a.target ?_ hit⟩
  have eq : (z.endAt d).line = some u := mu
  cases d <;> simp [SiteData.endAt] at eq <;> simp [SiteData.ids,eq]

theorem Audit.after (a : Audit M P l h 4 us) (sep : Apart l t)
    (frame : Frame M P t) (rows : StartRows M h t) :
    StartRows M ((replaces l us).result 4 h) t := by
  let g := Reindex.apply h us
  let a' := Anchor.applyAll g (Anchor.batch l.fresh)
  let k := (replaces l us).result 4 h
  have keys : k.keys = h.keys := Segment.domain ..
  have same : Steady M h g := a.only.keeps h
  have sixth (i w) (m : Read g i 6 w) : Read k i 6 w := by
    have x : Hull.Field a' i 6 w := Anchor.read m (Anchor.preserve g (Anchor.batch l.fresh)) (by decide)
    have poke {q : Heap} {o : Option ℕ} {j : Fin 10} {v}
        (r : Hull.Field q i 6 w) (ne : j ≠ 6) : Hull.Field (updField q o j v) i 6 w := by
      cases o
      · exact r
      exact r.keep (.inr ne.symm)
    unfold k Segment.result Ends.patch
    exact poke (poke (poke (poke (poke x (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)
  constructor
  · intro z m d
    have eq : Move g k z := ⟨keys.trans same.1.symm,fun i mi =>
      ((sep.rows z m i mi).toUnwritten.keep _ 4).trans
        (Anchor.away (sep.rows z m i mi).cache),sixth⟩
    exact eq.endpoint ((rows.pins _ m d).keep same)
  · have start := rows.path.frame (g:=g) (xs:=t.fresh.toFinset.biUnion Anchor.siteRows)
      (by
        intro i mi
        obtain ⟨x,mx,at_⟩ := Finset.mem_biUnion.mp mi
        exact same.2 i (frame.fixed _ (List.mem_toFinset.mp mx) _ at_)) (Finset.Subset.refl _)
    have mid : Anchor.Path a' t.fresh := start.move (Anchor.preserve _ _)
    exact mid.frame (g:=k) (xs:=t.fresh.toFinset.biUnion Anchor.siteRows)
      (by
        intro i mi
        obtain ⟨x,mx,at_⟩ := Finset.mem_biUnion.mp mi
        exact (sep.anchors _ (List.mem_toFinset.mp mx) _ at_).keep a' 4) (Finset.Subset.refl _)
  change t.ends.Ready k
  exact ⟨by simpa only [Live,keys] using rows.ends.pre,by simpa only [Live,keys] using rows.ends.post,
    by simpa only [Live,keys] using rows.ends.first,by simpa only [Live,keys] using rows.ends.last,
    by rw [keys];exact rows.ends.root⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish

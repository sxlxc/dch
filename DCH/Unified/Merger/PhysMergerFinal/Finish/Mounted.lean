module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.KeptGeometry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rebuilt
import Mathlib.Tactic

/-! The repair code may have suspended a splitter partway through a
query. The mounted graph stores the coloring of that splitter and a
site index. No initial all-both coloring is required at this point. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open DisjointCoreCreate
open Archive Incident
open Bridge
set_option maxRecDepth 4096

structure Mounted (d : Directory) (I J : Inputs) (K G : Finset Point) (q : Point)
    (u u' : Name) (p : Plan) (x : Data) (h : Heap) : Prop where
  graph : Graph x p.hull.root h
  names : RimRows I J q u u' x
  arcs : ∀ᶠ t in levels, Arcs x I J K G q t
  index : Catalog p x J G u'
  base : ∀ v ∈ x.all, ∀ i ∈ v.base, v.point.pt ∈ J.points ∧ i = d.base v.point.pt
  contour : IndexedHull.Interval p.hull (values d J G u') (delivered I J q) x
  interval : (p.hull.pre :: (Hull.ids (values d J G u') (delivered I J q) ++
    [p.hull.post])).Sublist (x.hull.map Loc.addr)
  owner : ∀ s ∈ x.both, ∀ o ∈ s.owner, OwnerAt x s o
  site : x.SiteIndex
  incidence : x.Anchored ∨ x.Unanchored
  marks : Marks x

variable {d : Directory} {I J : Inputs} {K G : Finset Point} {q : Point}
  {u u' : Name} {p : Plan} {x : Data} {r : ℕ} {g h : Heap} {tab : IncidentTable}
  {side flip : Bool} {L : List Point}

namespace Mounted
variable (a : Mounted d I J K G q u u' p x h)
include a

theorem pairs : (ownerPairs x).Perm (mixed x.hull) := by
  have sub : ownerPairs x ⊆ mixed x.hull := by
    intro pair m
    obtain ⟨o,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,k,e⟩ := List.mem_filterMap.mp n
    obtain ⟨_,_,_,_,_,_,_,_,_,_,used⟩ := (a.owner s k _ e).lines
    exact used.mixed
  obtain ⟨ys,perm,sl⟩ := List.subperm_iff.mp (a.index.simplePairs.subperm sub)
  rwa [sl.eq_of_length (a.index.countPairs.trans perm.length_eq.symm)]

theorem bypasses {qs rs} (run : Rebuilt p qs rs) : x.Bypasses := by
  rw [Data.Bypasses,a.index.jump]
  apply installed_owned a.index.surviving
  intro z m
  have old := a.index.retained
  obtain ⟨s,n,_,o,k,row,l,r⟩ := old.owners _ m
  have owner := a.owner _ n _ k
  obtain ⟨left,right,low,high⟩ := owner.members a.graph.hull
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pair⟩ := owner.lines
  have diff : o.left.side ≠ o.right.side := by
    rw [(mixed_mem pair.mixed).2.2];cases o.left.side <;> decide
  have nd := (List.nodup_cons.mp a.graph.unique).2
  simp only [List.nodup_append] at nd
  have uniq := nd.1.1.2.1
  obtain ⟨w,e,ls,ld,rs',rd⟩ := run.ports m
  have eq (j : Fin 10) := congrFun row j
  have v0 : o.left.node = z.l.node := Word.ptr.inj (eq 0)
  have v1 : o.right.node = z.r.node := Word.ptr.inj (eq 1)
  have v2 : o.leftSrc.node = z.a.node := Word.ptr.inj (eq 2)
  have v3 : o.rightSrc.node = z.b.node := Word.ptr.inj (eq 3)
  exact ⟨⟨s,n,o,k,diff,adjacent pair.mixed,l,old.atIndex uniq w.1 low (v2.trans ls),
      old.atIndex uniq w.2.1 left (v0.trans ld)⟩,
    ⟨s,n,o,k,diff,adjacent pair.mixed,r,old.atIndex uniq e.1 high (v3.trans rs'),
      old.atIndex uniq e.2.1 right (v1.trans rd)⟩⟩

theorem before_renewal {qs rs} (run : Rebuilt p qs rs)
    (edit : PerturbedEdit I K side q L J G flip)
    (updated : ∀ᶠ t in levels, (∀ b, CutFacts x (painted t J G) t b) ∧
      ∀ b, ∀ k ∈ x.family t b, StrictLocal k ((painted t J G).side (!b)).toFinset
        ((painted t J G).side b).toFinset)
    (hits : HitIndex x tab) (full : HitBalance.Complete x tab) : BareLogical x J G u' := by
  have legal := edit.pivot.2.2.2
  have cuts (b : Bool) : ((x.cuts b).map Cut.addr).Nodup := by
    have unique := (List.nodup_cons.mp a.graph.unique).2
    simp only [List.nodup_append,List.flatMap_append] at unique
    apply (Cut.addr_sub _).nodup
    cases b
    · exact unique.1.2.1.1
    exact unique.1.2.1.2.1
  have geom : ∀ᶠ t in levels, BareCertificate t (painted t J G) x ∧
      ∀ b, (x.cuts b).length ≤ (x.lane b).length := by
    filter_upwards [a.index.geometry,updated,rimSplice edit a.arcs,
      TieBookWrapper.padded legal G,CertRefine.PerturbBridge.tests J.points,
      a.marks.owners,a.marks.bracket_at] with t data update arc pad test owners brackets
    obtain ⟨nested,pool,lane,dirs⟩ := data
    have shape : Shape x J (painted t J G) t := ⟨nested,pool,lane,arc⟩
    have pr := shape.project a.graph pad test
    obtain ⟨facts,strict⟩ := update
    refine ⟨⟨?_,shape.visible,?_,a.incidence,?_⟩,?_⟩
    · intro b
      have f := facts b
      refine ⟨lane b,f.valid,f.active,f.apart,owners b,a.marks.pool b,
        strict b,brackets b,a.index.polarity b,?_,dirs b⟩
      intro s m o e
      have hit := ((a.owner _ (Log.both m) _ e).correct pr).2
      rw [a.index.polarity b s m] at hit
      exact hit
    · rw [← pr.edges]
      have perm := a.pairs.map (evalEdge t)
      rw [ownerPairs,List.map_map] at perm
      exact perm
    · exact fun _ n _ m => ((a.owner _ n _ m).correct pr).1
    intro b
    have bound := (facts b).length
    rwa [← lane b,List.length_map] at bound
  obtain ⟨_,⟨cert,count⟩,pad⟩ := (geom.and (TieBookWrapper.padded legal G)).exists
  exact ⟨legal,a.index.src,a.index.names,(a.names.order edit).1,count,a.index.capacity,
    a.bypasses run,a.site,HitBalance.oriented cuts cert pad.legal hits full,geom.mono fun _ g => g.1⟩

theorem logical_of_renewal {qs rs old} (run : Rebuilt p qs rs)
    (edit : PerturbedEdit I K side q L J G flip)
    (prior : ∀ᶠ t in levels, Certificate t (painted t I K) old)
    (renew : (∀ᶠ t in levels, DisjointCoreBack.Renewal p old x (painted t I K) (painted t J G) t) ∨
      KeptGeometry x J G)
    (hits : HitIndex x tab) (full : HitBalance.Complete x tab) : Logical x J G u' := by
  have updated : ∀ᶠ t in levels, GeometryAt x (painted t J G) t ∧
      ∀ b, ∀ k ∈ x.family t b, StrictLocal k ((painted t J G).side (!b)).toFinset
        ((painted t J G).side b).toFinset := by
    rcases renew with old | new_
    · filter_upwards [run.sound,prior,old] with t sound before cover
      exact ⟨cover.directions before sound,cover.strictLocal before sound⟩
    filter_upwards [new_.facts,new_.strict] with t facts strict
    exact ⟨facts,strict⟩
  exact (a.before_renewal run edit (updated.mono fun _ f =>
    ⟨fun d => (f.1 d).1,f.2⟩) hits full).complete (updated.mono fun _ f d => (f.1 d).2)

theorem logical {qs rs old} (run : Rebuilt p qs rs)
    (edit : PerturbedEdit I K side q L J G flip)
    (prior : ∀ᶠ t in levels, Certificate t (painted t I K) old)
    (renew : ∀ᶠ t in levels, DisjointCoreBack.Renewal p old x (painted t I K) (painted t J G) t)
    (hits : HitIndex x tab) (full : HitBalance.Complete x tab) : Logical x J G u' :=
  a.logical_of_renewal run edit prior (.inl renew) hits full

end Mounted

end DCH.Unified.Merger.PhysMergerFinal.Finish

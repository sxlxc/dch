module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Tags
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rebuilt
import Mathlib.Tactic

/-! Every renewed definition either has current vertices at both ends
or is the same symbolic line as a surviving old definition. -/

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


open SpineFront
variable {x y z : Data} {I J : Inputs} {K G : Finset Point} {u u' : Name} {p : Plan}
  {side flip : Bool} {a : Anchors} {lo hi : Loc} {xs : List Point} {vs : List Loc} {t : Params}

theorem born_or_old (cover : DisjointCoreBack.Renewal p x z I J t)
    (sound : ∀ b, (p.band b).Sound t) (b : Bool)
    (k : Shortcut) (mk : k ∈ z.family t b) :
    k ∈ x.family t b ∨ (k.left ∈ (J.side b).toFinset ∧ k.right ∈ (J.side b).toFinset) := by
  obtain ⟨band,cov⟩ := cover.bands b
  rw [band.family] at mk
  rcases Finset.mem_union.mp mk with ext | local_
  · exact .inl (cov.1 ext)
  obtain ⟨_,_,sym,renew,_,_,_⟩ := sound b band.gs band.gaps band.dg band.dm band.guards band.windows
    band.extents band.markers band.order band.sorted band.bounds band.localRun band.active
    band.disjoint band.outside
  rw [Renew.Window.result,sym,renew,MarkerGap.renewed] at local_
  rcases Finset.mem_union.mp local_ with kept | fresh
  · exact .inl (cov.2.1 (Finset.mem_filter.mp kept).1)
  obtain ⟨gap,mg,hit⟩ := Finset.mem_biUnion.mp fresh
  have eq := Option.mem_toFinset.mp hit
  have spec := MarkerGap.guardedCut_spec gap ((p.band b).markers.map (·.eval t)).toFinset
    (fun q mq => band.outside gap (List.mem_toFinset.mp mg) q (List.mem_toFinset.mp mq))
  dsimp only at spec
  rw [eq] at spec
  exact .inr ⟨upperVertices_subset _
    (MarkerGap.mem_vertices.mp (List.mem_filter.mp spec.1.left).1).1,upperVertices_subset _
    (MarkerGap.mem_vertices.mp (List.mem_filter.mp spec.1.right).1).1⟩

private theorem ends {c : Cut} {k : Shortcut} (hit : c.symbolic.evalOption t = some k) :
    c.left.eval t = k.left ∧ c.right.eval t = k.right := by
  unfold SymbolicCreate.SymShortcut.evalOption at hit
  split at hit
  · cases Option.some.inj hit;exact ⟨rfl,rfl⟩
  contradiction

theorem origins {qs rs}
    (model : Forecast x y I J K G side flip a lo hi xs vs)
    (prior : Logical x I K u) (current : Logical z J G u')
    (valid : ∀ v ∈ z.all, wellFormedTag v.point) (run : Rebuilt p qs rs)
    (renew : ∀ᶠ t in levels, DisjointCoreBack.Renewal p x z (painted t I K) (painted t J G) t) :
    ∀ d, ∀ c ∈ z.cuts d,
      (c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d) ∨
      ∃ v ∈ y.cuts d, c.left.point = v.left.point ∧ c.right.point = v.right.point := by
  intro d c mc
  let keys := (z.lane d).map Loc.point ++ (y.cuts d).flatMap (fun v => [v.left.point,v.right.point])
  obtain ⟨t,cert,old,now,done,cover,inj⟩ := (current.cert.and (prior.cert.and (model.exact.and
    (run.sound.and (renew.and (finite_scope current [c.left.point,c.right.point] keys)))))).exists
  have dir := cert.directions d
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  obtain ⟨left,right⟩ := ends ev
  obtain ⟨wl,wr⟩ := dir.cutPool _ mc
  have il := inj _ (List.mem_cons_self (a:=c.left.point))
  have ir := inj c.right.point (by simp)
  rcases born_or_old cover done d k mk with before | birth
  · have m := ((now d).1.exactFamily k).mpr ⟨before,(dir.active k mk).1⟩
    obtain ⟨v,mv,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
    obtain ⟨l,r⟩ := ends eq
    obtain ⟨a,ma,_,ll,rr⟩ := model.cuts d v mv
    obtain ⟨w1,w2⟩ := (old.directions d).cutPool _ (CutList.retained_mem.mp ma).1
    refine .inr ⟨v,mv,il _ ?_ wl (ll.symm ▸ w1) (left.trans l.symm),
      ir _ ?_ wr (rr.symm ▸ w2) (right.trans r.symm)⟩
    all_goals exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,mv,by simp⟩)
  have live {q : Loc} (hit : q.eval t ∈ (painted t J G).side d) (wf : wellFormedTag q.point)
      (key : q.point ∈ [c.left.point,c.right.point]) : q.point ∈ source J G d := by
    rw [←dir.source] at hit
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp hit
    rw [←current.sources]
    exact List.mem_map.mpr ⟨v,mv,(inj _ key _ (List.mem_append_left _ (List.mem_map_of_mem mv))
      wf (valid _ (inAll mv)) eq.symm).symm⟩
  exact .inl ⟨live (q:=c.left) (left.symm ▸ List.mem_toFinset.mp birth.1) wl (by simp),
    live (q:=c.right) (right.symm ▸ List.mem_toFinset.mp birth.2) wr (by simp)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish

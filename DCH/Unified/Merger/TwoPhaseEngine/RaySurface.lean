module
public import DCH.Unified.Merger.TwoPhaseEngine.RayBracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

open Overlay

theorem IsEnd.extreme (e : IsEnd x sd back u) (p : Profile x sd τ T G) :
    u ∈ x.lane sd ∧ ∀ z ∈ UpperChain T, ahead back z (u.eval τ) := by
  obtain ⟨pre,eq⟩ := e
  have ord := upperChain_increasing T
  cases back
  · change x.lane sd = pre ++ [u] at eq
    rw [←p.chain,eq,List.map_append,List.map_singleton] at ord ⊢
    refine ⟨by simp,?_⟩
    intro z mz
    rcases List.mem_append.mp mz with m|m
    · exact ((List.pairwise_append.mp ord).2.2 _ m _ List.mem_cons_self).le
    obtain rfl := List.mem_singleton.mp m
    exact le_rfl
  have shape : x.lane sd = u :: pre.reverse := by
    simpa [ColumnRay.order] using congrArg List.reverse eq
  rw [←p.chain,shape,List.map_cons] at ord ⊢
  refine ⟨List.mem_cons_self,?_⟩
  intro z mz
  rcases List.mem_cons.mp mz with rfl|m
  · exact le_rfl
  exact ((List.pairwise_cons.mp ord).1 _ m).le

theorem Profile.surface (p : Profile x sd τ T G) (pin : PinnedLane x f sd)
    (setup : Setup x sd τ f c j back) (sg : Accurate x sd τ j.line) :
    Surface x sd back τ c j.line := by
  refine ⟨?_,?_,?_⟩
  · intro w m
    have y := p.projection (back:=back) pin sg m
    exact ⟨y.sign,y.visible.1,y.dir⟩
  · intro w e dir pos
    obtain ⟨m,ext⟩ := e.extreme p
    have free : w.shortcut = none := by
      rcases p.project (back:=back) pin m with ⟨plain,_⟩|⟨k,mk,_,_,lo,hi⟩
      · exact plain
      have edge := (p.cuts k mk).1
      cases back
      · exact (hi.not_ge (ext _ (mem_upperChain.mpr (p.raw edge.2.1)))).elim
      exact (lo.not_ge (ext _ (mem_upperChain.mpr (p.raw edge.1)))).elim
    rw [plain_sample free] at pos
    refine ⟨sg _ (List.mem_map_of_mem m),pos,dir,?_⟩
    intro y le
    refine ⟨subset_closure (clipped_below ((p.clear _ m).mpr free).1 rfl le),fun inside => ?_⟩
    rw [←discretize_exact,interior_iff_roof,discretize_innerSpan] at inside
    obtain ⟨⟨⟨a,ma,lt⟩,b,mb,gt⟩,_⟩ := inside
    cases back
    · exact gt.not_ge (ext _ mb)
    exact lt.not_ge (ext _ ma)
  intro v u stop ahead' prior
  have plain := prior.elim And.left (stop.inner_clear p pin sg)
  obtain ⟨a,b,selected,inner,edge,l,r,far,near⟩ := stop.edge p pin sg plain
  refine ⟨a,b,selected,inner,incident_face setup edge l r ?_ (far ▸ stop.2) ?_⟩
  · rw [←far]
    have dir := (p.projection (back:=back) pin sg stop.1.mem.2).dir
    cases back
    · exact le_trans ahead' dir
    exact le_trans dir ahead'
  rw [near]
  rcases prior with ⟨_,h⟩ | h
  · exact .inl h
  rw [plain_sample plain] at h
  exact .inr ((side_iff (sg v (List.mem_map_of_mem stop.1.mem.1))).mp h)

end DCH.Unified.Merger.TwoPhaseEngine.Wing

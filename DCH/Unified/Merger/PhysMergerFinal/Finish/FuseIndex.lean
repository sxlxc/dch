module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseHitIndex
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookCertificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate
open Relabel (loc)
variable {x dst : Data} {root : ℕ} {h g base : Heap} {tab : IncidentTable}
  {u v : Loc} {d b : Bool} {z : SiteData} {e : BoundRec} {q : Line}

namespace Relabeled
variable (a : Relabeled x dst)

include a
theorem index (ok : x.SiteIndex) : dst.SiteIndex := by
  constructor
  · intro b z mz free
    rw [a.archive] at mz
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mz
    obtain ⟨xs,ys,cut,lo,hi⟩ := ok.span b _ ms (by simpa [Incident.site] using free)
    refine ⟨xs.map (loc a.tags),ys.map (loc a.tags),?_,?_,?_⟩
    · rw [a.lane,cut,List.map_append,List.map_append];rfl
    · change (s.inner.map _ ++ _).head? = some (loc a.tags s.lo.vertex)
      rw [←List.map_append,List.head?_map,lo];rfl
    change (_ ++ s.inner.map _).getLast? = some (loc a.tags s.hi.vertex)
    rw [←List.map_append,List.getLast?_map,hi];rfl
  intro b z mz i r lk j k ptr
  rw [a.archive] at mz
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mz
  rw [Incident.entries]
  exact ok.targets _ _ ms i r lk j k ptr

theorem free (m : x.Unanchored) : dst.Unanchored := by
  intro w mw
  rw [a.all] at mw
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
  change a.tags.incident v = _
  rw [a.incident]
  exact m v mv

theorem hull_subset (m : x.hull ⊆ x.all) : dst.hull ⊆ dst.all := by
  rw [a.hull,a.all];exact List.map_subset _ m

theorem hull_addresses : dst.hull.map Loc.addr = x.hull.map Loc.addr := by
  rw [a.hull,List.map_map];rfl

theorem mass : DisjointCore.slots dst.both = DisjointCore.slots x.both := by
  simp [a.both,DisjointCore.slots,Incident.site,Function.comp_def]

theorem clean_bound (ok : CleanBound (x.lane d) e) :
    CleanBound (dst.lane d) (Incident.bound a.tags e) := by
  constructor
  · intro kind l ml
    obtain ⟨q,mq,rfl⟩ := Option.map_eq_some_iff.mp ml
    obtain ⟨p,r,s⟩ := ok.bare kind q mq
    simp [Incident.line,p,r,s]
  intro kind l ml none v mv
  obtain ⟨q,mq,rfl⟩ := Option.map_eq_some_iff.mp ml
  obtain ⟨w,mw,rfl⟩ := Option.map_eq_some_iff.mp mv
  rw [a.lane,List.head?_map,List.getLast?_map]
  rcases ok.terminal kind q mq (by simpa [Incident.line] using none) w mw with l|r
  · exact .inl (by rw [l];rfl)
  exact .inr (by rw [r];rfl)

theorem bounds (old : Boundaries x) : Boundaries dst := by
  intro d z mz e me
  rw [a.archive] at mz
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mz
  rcases List.mem_cons.mp me with rfl|k
  · exact a.clean_bound (old d _ ms _ List.mem_cons_self)
  cases List.mem_singleton.mp k
  exact a.clean_bound (old d _ ms _ (by simp))

theorem oriented {I : Inputs} {K : Finset Point} {u : Name}
    {gone : List Cut} (p : a.Retained gone) (safe : SafeLines x gone)
    (logic : BareLogical x I K u) (b) (s) (ms : s ∈ dst.archive b)
    (e) (me : e ∈ [s.lo,s.hi]) (kind : e.kind = .established) (l) (ml : l ∈ e.line)
    (v) (mv : v ∈ l.hitA) (w) (mw : w ∈ l.hitB) :
    dst.segment (!b) v v w ∨ ∃ k ∈ dst.cuts (!b), k.left = v ∧ k.right = w := by
  rw [a.archive] at ms
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ms
  have end_ : ∃ q ∈ [z.lo,z.hi], Incident.bound a.tags q = e := by
    exact List.mem_map.mp (show e ∈ [z.lo,z.hi].map (Incident.bound a.tags) from me)
  obtain ⟨q,mq,rfl⟩ := end_
  obtain ⟨r,mr,rfl⟩ := Option.map_eq_some_iff.mp ml
  obtain ⟨i,mi,rfl⟩ := Option.map_eq_some_iff.mp mv
  obtain ⟨j,mj,rfl⟩ := Option.map_eq_some_iff.mp mw
  rcases logic.oriented b z mz q mq kind r mr i mi j mj with ⟨_,pre,post,cut⟩|⟨k,mk,lo,hi⟩
  · exact .inl ⟨rfl,pre.map _,post.map _,by rw [a.lane,cut,List.map_append];rfl⟩
  have off : k ∉ gone := fun n => ((safe b z mz q mq r mr k n).2.1 _ mi).1 lo.symm
  exact .inr ⟨_,p.keep _ _ mk off,congrArg (loc a.tags) lo,congrArg (loc a.tags) hi⟩

end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish

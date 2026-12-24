module
public import DCH.Unified.Merger.SpineFront.WashSites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Sweep
open ArchivePath Crossing
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}
variable {ws : Port → Word} {ds : List Visit} {d : Visit} {root : ℕ} {base old : Heap}
  (live : ViewGraph x root base old tab) (mp : p ∈ x.all)
  (sp : Split s.heap h f) (path : LaneAccess x tab p flip h)
  (nil : s.reg 0 = .nil) (guard : s.reg 4 = .ptr p.cache)
  (same : ∀ j ∈ sitePorts, s.reg j = ws j)

include live
theorem visit_origin {i} (mv : v ∈ x.all) (ok : active p flip v)
    (e : Origins.get (tab v) high = some i) (sel : Word.ptr i ∈ sitePorts.map ws) :
    Seen x tab p flip ws (Work sitePorts) (tab v).addr := by
  obtain ⟨z,mz,⟨_,eq⟩,rfl⟩ := (live.origins _ mv high i).mp e
  obtain ⟨q,mq,ptr⟩ := List.mem_map.mp sel
  exact ⟨⟨q,high,false⟩,List.mem_flatMap.mpr ⟨_,mq,by cases high <;> simp⟩,
    z,mz,ptr,_,show chosen (z.endAt high) false = some v by simp [chosen,eq],ok,mv,rfl⟩

theorem visit_hit {i} (mv : v ∈ x.all) (ok : active p flip v)
    (e : i ∈ (tab v).hitSites.read) (sel : Word.ptr i ∈ sitePorts.map ws) :
    Seen x tab p flip ws (Work sitePorts) (tab v).addr := by
  obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d := (List.mem_append.mp mv).elim
    (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  obtain ⟨z,mz,rfl,high,_,l,el,u,eu,_,_,eq,_⟩ :=
    Scrubbing.end_hit ((live.hits.segment _ _ md).mem_iff.mp e)
  subst u
  obtain ⟨q,mq,ptr⟩ := List.mem_map.mp sel
  have store : (z.endAt high).stored x base := by
    obtain ⟨_,lo,hi⟩ := Scrubbing.site_old live.graph mz
    cases high <;> assumption
  have route : l.route = none := by
    rcases (store.2.2 l el).2.2.2.1 with ⟨r,_⟩|⟨c,mc,_,src⟩
    · exact r
    have key : v.cache ∈ cutKeys x := List.mem_flatMap.mpr
      ⟨_,mc,by rcases src _ eu with a|a <;> simp [Cut.ids,a]⟩
    exact ((List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
      live.graph.unique).2).1).2.2 _ (TaggedLane.cache_key mv) _ key rfl).elim
  refine ⟨⟨q,high,true⟩,List.mem_flatMap.mpr ⟨_,mq,by cases high <;> simp⟩,
    z,mz,ptr,_,?_,ok,mv,rfl⟩
  change chosen (z.endAt high) true = some v
  simp [chosen,show _ = some l from el,route,show _ = some v from eu]

theorem coverage {i} {j : Fin 10} (mv : v ∈ x.all) (ok : active p flip v)
    (slot : 4 ≤ j.val) (e : incidentRow (tab v) j = .ptr i) (sel : Word.ptr i ∈ sitePorts.map ws) :
    Seen x tab p flip ws (Work sitePorts) (tab v).addr := by
  have origin (d) (eq : optPtr (Origins.get (tab v) d) = .ptr i) :=
    visit_origin live mv ok (show Origins.get (tab v) d = some i by
      cases h : Origins.get (tab v) d <;> simp [h,optPtr] at eq ⊢;exact eq) sel
  have seg (n) (eq : optPtr ((tab v).hitSites n) = .ptr i) :=
    visit_hit live mv ok (List.mem_filterMap.mpr ⟨_,List.mem_ofFn.mpr ⟨n,rfl⟩,
      show (tab v).hitSites n = some i by
        cases h : (tab v).hitSites n <;> simp [h,optPtr] at eq ⊢;exact eq⟩) sel
  fin_cases j
  all_goals first | contradiction | exact origin true e | exact origin false e |
    exact seg 0 e | exact seg 1 e | exact seg 2 e | exact seg 3 e

end Sweep

end DCH.Unified.Merger.SpineFront

module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Scrubbing

variable {x : Data} {r : ℕ} {h g k : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {s : Store R_win 10} {dest : Targets} {z : SiteData} {v : Loc} {c : Cut} {d : Bool}
  {t : Params} {J : Inputs} {i : ℕ}

def Visited (dest : Targets) (i : ℕ) := Word.ptr i ∈ jobs.map dest

structure Traversed (x : Data) (tab : IncidentTable) (s : Store R_win 10) (dest : Targets) : Prop where
  ends : ∀ z ∈ x.both, selected s z.addr → ∀ high,
    let b := z.endAt high
    Visited dest (tab b.vertex).addr ∧ hitPtr x tab b ∈ jobs.map dest ∧ hitCut b ∈ jobs.map dest

theorem traversed (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (nil : (windowBank s).reg 4 = .nil)
    (paths : ∀ j ∈ jobs, Ready (windowBank s) k (tag x tab) dest j) :
    Traversed x tab s dest := by
  constructor
  intro z mz sel high
  obtain ⟨p,mp,start⟩ := List.mem_map.mp ((port_selection _).mpr sel)
  have visit (q : Job) (n : q ∈ ends p (field high)) : q ∈ jobs := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨p,mp,?_⟩
    cases high
    · exact List.mem_append_left _ n
    exact List.mem_append_right _ n
  have tr := trace_end live log mz high
  exact ⟨trace_visit nil paths (visit _ (.head _)) start tr.origin,
    trace_visit nil paths (visit _ (.tail _ (.head _))) start tr.segment,
    trace_visit nil paths (visit _ (.tail _ (.tail _ (.head _)))) start tr.shortcut⟩

theorem Traversed.origin (walk : Traversed x tab s dest) (m : z ∈ x.both)
    (sel : selected s z.addr) {high : Bool} (at_ : OriginAt z high v) :
    Visited dest (tab v).addr := by
  rw [← at_.2]
  exact (walk.ends _ m sel high).1

theorem end_hit {edge : Loc → Loc → Prop}
    (m : i ∈ hitList (x.archive d) edge) :
    ∃ z ∈ x.both, i = z.addr ∧ ∃ high, (z.endAt high).hits edge := by
  obtain ⟨z,mz,rfl,hit⟩ := mem_hitList.mp m
  refine ⟨z,?_,rfl,hit.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)⟩
  cases d
  · exact List.mem_append_left _ mz
  exact List.mem_append_right _ mz

theorem Traversed.segment (walk : Traversed x tab s dest)
    (m : i ∈ hitList (x.archive (!d)) (x.segment d v)) (sel : selected s i) :
    Visited dest (tab v).addr := by
  obtain ⟨z,mz,rfl,high,_,l,el,u,eu,_,_,rfl,xs,ys,e⟩ := end_hit m
  have mv : u ∈ x.all := inAll (x:=x) (b:=d) (by simp [e])
  have got := (walk.ends _ mz sel high).2.1
  unfold hitPtr at got
  rw [show _ = some l from el,Option.bind_some,show _ = some u from eu] at got
  rw [Option.bind_some,ite_eq_left mv] at got
  exact got

theorem same_cut {cs : List Cut} {a b : Cut} (nd : (cs.flatMap Cut.ids).Nodup)
    (ma : a ∈ cs) (mb : b ∈ cs) (i : ℕ) (l : i ∈ a.ids) (u : i ∈ b.ids) : a = b := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp ma with rfl|ma <;> rcases List.mem_cons.mp mb with e|mb
    · exact e.symm
    · exact (nd.2.2 _ l _ (List.mem_flatMap.mpr ⟨_,mb,u⟩) rfl).elim
    · subst b;exact (nd.2.2 _ u _ (List.mem_flatMap.mpr ⟨_,ma,l⟩) rfl).elim
    exact ih nd.2.1 ma mb

theorem Traversed.shortcut (walk : Traversed x tab s dest) (graph : Graph x r h)
    (_dir : Direction t J x d) (_legal : J.Legal) (mc : c ∈ x.cuts d)
    (m : i ∈ hitList (x.archive (!d)) c.edge) (sel : selected s i) : Visited dest c.addr := by
  obtain ⟨z,mz,rfl,high,_,l,el,u,eu,_,_,eq,_⟩ := end_hit m
  have got := (walk.ends _ mz sel high).2.2
  unfold hitCut at got
  have store : (z.endAt high).stored x h := by
    obtain ⟨_,lo,hi⟩ := site_old graph mz
    cases high <;> assumption
  have src := (store.2.2 l el).2.2.2.1
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2
  subst u
  rcases src with ⟨_,mem⟩|⟨q,mq,route,end_⟩
  · exact (nd.2 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (mem _ eu)))) _ (List.mem_flatMap.mpr
        ⟨_,Cut.both mc,by simp [Cut.ids]⟩) rfl).elim
  have e := same_cut nd.1 (Cut.both mc) mq c.left.cache (by simp [Cut.ids])
    (by rcases end_ _ eu with e|e <;> simp [Cut.ids,e])
  subst q
  rw [show _ = some l from el,Option.bind_some,route] at got
  exact got

end Scrubbing
end DCH.Unified.Merger.DisjointCoreWindow

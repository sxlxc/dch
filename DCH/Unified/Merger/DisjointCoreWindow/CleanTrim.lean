module
public import DCH.Unified.Merger.DisjointCoreWindow.ExteriorIndices
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing

variable {x : Data} {r : ℕ} {h g k w f u : Heap} {base tab : IncidentTable} {dead : Finset ℕ}
  {s y : Store R_win 10} {a : Anchors} {b : Bool}

theorem root_tag (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead) :
    tag x tab r = none := by
  apply tag_old live log (Finmap.mem_of_lookup_eq_some live.graph.header)
  exact fun m => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_left _ (List.mem_append_right _ ((Cut.addr_sub _).subset m)))

theorem ExteriorIndices.chains (idx : ExteriorIndices x tab s k w)
    (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead) :
    Chains w (archives x) := by
  have origin := of_log live log
  have same (d : Bool) (i : ℕ) (m : i ∈ archives x d) : w.lookup i = k.lookup i := by
    have e := member_iff.mpr (show ∃ d, i ∈ archives x d from ⟨d,m⟩)
    rw [both_eq] at e
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp e
    exact idx.other _ (tag_site live log (List.mem_flatMap.mpr ⟨z,n,by simp [SiteData.ids]⟩))
  refine ⟨fun d => ⟨(origin.path d).1.move ?_,(origin.path d).2.move ?_⟩,origin.unique⟩
  · exact fun i m _ lk => ⟨_,(same d i m).trans lk,rfl⟩
  exact fun i m _ lk => ⟨_,(same d i (List.mem_reverse.mp m)).trans lk,rfl⟩

theorem ExteriorIndices.pivot (idx : ExteriorIndices x tab s k w)
    (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (det : Detached x r w u y) (pos : Located x b a) :
    PivotRows a (scrubIncident s (tab a.pivot)) u := by
  obtain ⟨i,hi,e,_⟩ := pos.source
  have mv := (e ▸ List.getElem_mem hi : a.pivot ∈ x.lane b)
  have mp := inAll mv
  have same (j) (m : j ∈ laneIds x) := (det.same j (lane_away live.graph j m).1
    (lane_away live.graph j m).2).trans (idx.other j (tag_lane live log m))
  have rd := log.pivot live pos
  obtain ⟨q,lk,more⟩ := rd.node
  have off (j : ℕ) (m : tag x tab j = none) : (tab a.pivot).addr ≠ j := by
    rintro rfl
    rw [tag_incident live log mp] at m
    contradiction
  have away : (tab a.pivot).addr ∉ both (archives x) := by
    rw [both_eq]
    intro hit
    obtain ⟨z,m,eq⟩ := List.mem_map.mp hit
    exact off _ (tag_site live log (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)) eq.symm
  exact ⟨(same _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mp)))).trans rd.loc,
    (same _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mp)))).trans rd.cache,
    ⟨_,(same _ (List.mem_append_right _ (List.mem_map_of_mem mp))).trans lk,more⟩,
    (det.same _ (off _ (root_tag live log)) away).trans (idx.incident b _ mv).1.record,
    rd.distinct,rd.apart⟩

theorem ExteriorIndices.trim (idx : ExteriorIndices x tab s k w)
    (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (sp : Split y.heap w f) (cur : (windowBank s).reg 31 = .ptr r)
    (input : Loaded x (windowBank s)) (save : keep (windowBank s) (windowBank y)) :
    ∃ t u, trimRoutine.Runs y t 1220 y.size ∧ Split t.heap u f ∧
      Detached x r w u y ∧ keep (windowBank s) (windowBank t) := by
  obtain ⟨v,u,run,frame,det,regs⟩ := trim_chains_runs (s:=y) live.graph (idx.chains live log)
    ((idx.other _ (root_tag live log)).trans (root_live live log)) sp
    ((save 31 (by decide)).trans cur) (by
      intro j m
      rw [save j (ports_safe j m)]
      rcases input.sites j m with nil|⟨z,mz,rd⟩
      · exact .inl nil
      exact .inr ⟨_,by rw [both_eq];exact List.mem_map_of_mem mz,rd⟩)
  let ext := y.extra (R:=124) (K:=spare)
  have call := (ArchivePath.trim.toRoutine 0).bank_runs ext run
  rw [show (windowBank y).extend ext = y from Store.extend_base _] at call
  refine ⟨_,u,call,frame,det,?_⟩
  unfold windowBank
  rw [Store.base_extend]
  exact fun j m => (regs j m).trans (save j m)

end DCH.Unified.Merger.DisjointCoreWindow

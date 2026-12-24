module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutCommit
import Mathlib.Tactic

/-! A surviving cut header cannot be the incidence table of any old
or fresh locator. This is inherited from the pre-edit ownership split
for old vertices and follows from packet allocation for the new ones. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}


open Sweep

theorem table_off {src dst : Full} {d : Bool}
    (guard : SpineFront.GuardedEdit root I J K G u u' b flip p xs h f src dst
      owned before x data a lo hi rows l r vs)
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (log : StageLog x root lo a.pivot hi flip tab ws before ext (ids rows))
    (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ data.lane d)
    (rd : ext.lookup v.addr = some row) (ptr : row 6 = .ptr i) : i ∉ root :: cutKeys x := by
  obtain ⟨mid,start,post,change⟩ := guard.slab
  have past {q : Loc} (mq : q ∈ x.all) (ok : active a.pivot flip q) (eq : v = revised x a lo hi q) :
      i ∉ root :: cutKeys x := by
    obtain ⟨_,hit,cell,_⟩ := (post.current_index change live ov edit mq ok).loc
    have addr : v.addr = q.addr := by
      rw [eq,revised]
      split
      · subst q
        rfl
      rfl
    rw [←eq] at hit
    rw [log.read live.graph (guard.locations edit mv).2.1 (fun _ m =>
      (writes_off live m).2.2.2 (addr.symm ▸ List.mem_map_of_mem mq))] at rd
    cases Option.some.inj (rd.symm.trans hit)
    have key := Word.ptr.inj (ptr.symm.trans cell)
    intro m
    apply index_off live mq
    rw [←key]
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append_left _ (List.mem_append_right _ m))
  obtain ⟨pre,tail,span,now⟩ := guard.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have old (n : v ∈ remaining x a.pivot) : i ∉ root :: cutKeys x := by
    obtain ⟨m,ne⟩ := mem_remaining.mp n
    exact past m (.inr ne) (by simp [revised,ne])
  by_cases same : d = b
  · subst d
    by_cases fresh : v ∈ vs
    · cases flip
      · rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at change
        obtain ⟨patch,k,idx,e,_,step,dis,_,eq,fresh_,ready,_⟩ := change
        obtain ⟨_,u,⟨⟨_,lookup,link,_⟩,record⟩,_⟩ := ready.assets _ fresh
        have carry : ext.lookup v.addr = before.lookup v.addr := by
          apply log.read live.graph (guard.locations edit mv).2.1
          rintro _ ⟨y,my,⟨eq,_⟩|⟨eq,_⟩⟩
          · exact dis _ (ready.assets.loc fresh) (eq ▸ post.lane_live live ov step (node_key my))
          exact dis _ (ready.assets.loc fresh) (eq ▸ post.incident_live live ov step my)
        have stable : StableFields (patch ∪ stripped a idx k) before := by
          rw [eq,spliced];exact stable_link.trans (repair_stable _ _ _ _ _)
        obtain ⟨_,lk,six,_⟩ := stable _ _ (TieBookWrapper.leftRead lookup)
        cases Option.some.inj (rd.symm.trans (carry.trans lk))
        have key := Word.ptr.inj (ptr.symm.trans (six.trans link))
        intro hit
        apply fresh_ _ (Finmap.mem_of_lookup_eq_some record)
        rw [←key]
        rcases List.mem_cons.mp hit with rfl | hit
        · exact Finmap.mem_of_lookup_eq_some post.exterior.header
        rw [key]
        obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (show u.addr ∈ h from by
          rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
          apply live.placed.old
          rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
          exact .tail _ (List.mem_append_left _ (List.mem_append_right _ (key ▸ hit))))
        exact Finmap.mem_of_lookup_eq_some ((post.keep _ (List.mem_append_right _ (key ▸ hit))).trans lk)
      rw [guardChange,ite_eq_left rfl] at change
      obtain ⟨_,_,_,_,_,rfl,_,_⟩ := change
      obtain rfl := List.mem_singleton.mp fresh
      exact past (inAll mp) (.inl rfl) (by simp [revised])
    apply old
    apply outside_span live.graph span
    simp [now] at mv
    simp
    tauto
  have other : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  rw [other,guard.model.other,←other] at mv
  apply old
  apply mem_remaining.mpr
  refine ⟨inAll mv,?_⟩
  rintro rfl
  exact same ((lane_side live.graph mv).symm.trans (lane_side live.graph mp))

theorem index_away (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.lane d)
    (rd : job.ext.lookup v.addr = some row) (ptr : row 6 = .ptr i) :
    i ∉ root :: cutKeys job.x := by
  obtain ⟨_,_,trace,lanes,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,live,ov,guard,_,log⟩ := trace.audit
  rw [lanes] at mv
  exact table_off guard live ov log edit mv rd ptr

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPair
import Mathlib.Tactic

/-! An audit of both linked lists gives the actual pair of ready segments, a frame for the caller, and exact hit multiplicities. -/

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

variable {l t : Segment} {P : ℕ → Prop} {plan : Plan} {f : Heap}

structure Input (M : Layout) (P : ℕ → Prop) (h : Heap) (l t : Segment) : Prop where
  west : StartRows M h l
  east : StartRows M h t
  low : Frame M P l
  high : Frame M P t
  apart : Apart l t
  bound : capacity M h (requests M (l.fresh ++ t.fresh))

structure Finished (M : Layout) (P : ℕ → Prop) (h : Heap) (l t : Segment)
    (us vs : List Reindex.Update) : Prop where
  west : Audit M P l h 4 us
  east : Audit M P t ((replaces l us).result 4 h) 5 vs

theorem Input.run (a : Input M P h l t) :
    ∃ us vs, Finished M P h l t us vs := by
  have eq : requests M (l.fresh ++ t.fresh) =
      fun i => requests M l.fresh i ++ requests M t.fresh i := by
    funext i;rw [requests,List.flatMap_append];rfl
  obtain ⟨us,low⟩ := a.low.execute a.west 4 (capacity.left
    (q:=requests M t.fresh) (eq ▸ a.bound))
  obtain ⟨vs,high⟩ := a.high.execute (low.after a.apart a.high a.east) 5
    (low.rest a.east.pins a.bound)
  exact ⟨_,_,low,high⟩

theorem Finished.hits (a : Finished M P h l t us vs) (m : M.mutable i) :
    let dst := siteHeap (replaces l us) (replaces t vs) h
    (busy M dst i).Perm (requests M (l.fresh ++ t.fresh) i ++ busy M h i) := by
  have n := (a.east.hits i m).trans ((a.west.hits i m).append_left _)
  rw [←List.append_assoc] at n
  rw [requests,List.flatMap_append]
  exact n.trans (List.perm_append_comm.append_right _)

structure Setup (plan : Plan) (f : Heap) : Prop where
  rows : ∀ qs rs g, WithCuts plan qs rs g → ∃ M l t,
    siteArgs l t = siteArgs plan.west plan.east ∧
    l.fresh.length + t.fresh.length = plan.count ∧ Input M (Watch plan f) g l t

theorem Setup.sites (a : Setup plan f) : SiteProof plan f := by
  intro qs rs g done
  obtain ⟨M,l,t,eq,_,inp⟩ := a.rows _ _ _ done
  obtain ⟨_,_,out⟩ := inp.run
  exact ⟨_,_,out.west.ready,out.east.ready,eq,fun i m =>
    ⟨out.west.outside i m,out.east.outside i m⟩⟩

theorem Setup.stages (a : Setup plan f) (prep : Prepared plan)
    (cuts : ∀ qs rs h, Bridged plan qs rs h → ∃ f, CutInput plan.left plan.right h f) :
    Nonempty (Stages plan) := by
  apply prep.stages cuts
  intro qs rs g done
  obtain ⟨M,l,t,eq,n,inp⟩ := a.rows _ _ _ done
  obtain ⟨_,_,out⟩ := inp.run
  exact ⟨_,_,out.west.ready,out.east.ready,eq,n⟩

theorem Input.replay (a : Input M P h l t) {l' t' : Segment}
    (one : l'.Ready h) (two : t'.Ready (l'.result 4 h)) (eq : siteArgs l' t' = siteArgs l t) :
    ∃ us vs, Finished M P h l t us vs ∧
      siteHeap l' t' h = siteHeap (replaces l us) (replaces t vs) h := by
  obtain ⟨us,vs,done⟩ := a.run
  obtain ⟨u,run,old,_⟩ := spliceSitesCoreRoutine_runs one two
  obtain ⟨v,go,new,_⟩ := spliceSitesCoreRoutine_runs done.west.ready done.east.ready
  rw [eq] at run
  exact ⟨_,_,done,old.symm.trans ((congrArg Store.heap (deterministic run go)).trans new)⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish

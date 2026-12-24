module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleared
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRecast
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



theorem Frame.retained (fr : Frame x h root d vs gone cs g)
    (mu : u ∈ (discard x d cs).cuts b) : u ∈ x.cuts b := by
  by_cases eq : d = b
  · subst b
    rw [own] at mu
    exact fr.sub mu
  rwa [other eq] at mu

theorem Frame.cleared_tips {J : Inputs} {G : Finset Point}
    (fr : Frame x h root d vs gone cs g) (old : ∀ b, SpineFront.HistoricalTips x J G b) :
    ∀ b, SpineFront.HistoricalTips (Fuse.cleared x d cs vs) J G b := by
  intro b
  have pts : ((Fuse.cleared x d cs vs).lane b).map Loc.point = (x.lane b).map Loc.point :=
    cleared_points
  apply (old b).renew pts
  intro u mu q mq
  rw [cleared_cuts] at mu
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mu
  exact .inr ⟨_,fr.retained mz,mq⟩

theorem Frame.cleared_tagged (fr : Frame x h root d vs gone cs g)
    (old : TaggedCuts x) : TaggedCuts (Fuse.cleared x d cs vs) :=
  by
    intro b u mu
    rw [cleared_cuts] at mu
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mu
    exact old b z (fr.retained mz)

theorem Frame.cleared_tracked (fr : Frame x h root d vs gone cs g)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ ∀ b, Tracked x (I τ) τ b) :
    ∀ᶠ τ in levels, (I τ).Legal ∧ ∀ b, Tracked (Fuse.cleared x d cs vs) (I τ) τ b := by
  filter_upwards [geo] with τ info
  refine ⟨info.1,?_⟩
  intro b
  have sub : (Fuse.cleared x d cs vs).family τ b ⊆ x.family τ b := by
    rw [cleared_family]
    intro w mw
    obtain ⟨u,mu,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mw)
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨u,fr.retained mu,ev⟩)
  have len : ((discard x d cs).cuts b).length ≤ (x.cuts b).length := by
    by_cases e : d = b
    · subst b
      rw [own,←fr.order.length_eq,List.length_append]
      omega
    rw [other e]
  refine ⟨⟨?_,?_,
    fun _ mw => (info.2 b).active _ (sub mw),
    fun _ mu _ mv ne => (info.2 b).apart (sub mu) (sub mv) ne⟩,?_,?_,
    fun _ mw => (info.2 b).strict _ (sub mw)⟩
  · rw [cleared_cuts,List.length_map]
    exact len.trans (info.2 b).length
  · intro u mu
    rw [cleared_cuts] at mu
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mu
    exact (info.2 b).valid z (fr.retained mz)
  · change ((x.lane b).map (wipe vs)).map _ = _
    rw [List.map_map]
    exact (info.2 b).source
  intro u mu z ev v mv mark
  rw [cleared_cuts] at mu
  obtain ⟨u',mu',rfl⟩ := List.mem_map.mp mu
  change v ∈ (x.lane b).map (wipe vs) at mv
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv

  rw [(wipe_ne (vs:=vs) (v:=q) (by rw [mark];simp)).2] at mark
  exact (info.2 b).covered _ (fr.retained mu') z ev q mq mark

theorem Frame.cleared_ready {us : List Loc} (fr : Frame x h root d us gone cs g)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ ∀ b, Tracked x (I τ) τ b)
    (inc : us ⊆ x.lane d) (eq : us = l::vs ++ [r]) (ready : ReadyRun x I d l r vs) :
    ReadyRun (Fuse.cleared x d cs us) I d (wipe us l) (wipe us r) (vs.map (wipe us)) := by
  filter_upwards [geo,ready] with τ info run
  obtain ⟨m,hit⟩ := run
  have elig : m.eligible (protectedCuts m) = us.map (Loc.eval τ) := by
    rw [eq,List.map_append,List.map_cons,List.map_singleton]
    exact hit
  have family : (Fuse.cleared x d cs us).family τ d = protectedCuts m :=
    (cleared_family d).trans (fr.protected_family info.1 (info.2 d) inc elig)
  obtain ⟨new_,_,_,_,same⟩ := shrink_gap m (fun u mu => ((info.2 d).active u mu).2) family
  refine ⟨new_,?_⟩
  rw [matchesRun,same,List.map_map]
  exact hit

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse

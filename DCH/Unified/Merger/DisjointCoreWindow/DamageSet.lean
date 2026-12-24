module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

def ownerSites (x : Data) (o : OwnerRec) : Finset ℕ :=
  ((x.both.filter fun z => decide (z.owner = some o)).map SiteData.addr).toFinset

def originSites (x : Data) (v : Loc) (high : Bool) : Finset ℕ :=
  ((x.both.filter fun z => decide (OriginAt z high v)).map SiteData.addr).toFinset

def localSites (x : Data) (d : Bool) (lo p hi : Loc) :=
  (damageOwners x lo p hi).biUnion (ownerSites x) ∪
  [lo,p,hi].toFinset.biUnion (fun v => originSites x v true ∪ originSites x v false) ∪
  [lo,p].toFinset.biUnion (fun v => (hitList (x.archive (!d)) (x.segment d v)).toFinset)

def damageSites (x : Data) (d : Bool) (lo p hi : Loc) (cuts : Finset Cut) :=
  localSites x d lo p hi ∪ cuts.biUnion (fun c => (hitList (x.archive (!d)) c.edge).toFinset)

variable {x : Data} {r : ℕ} {h g : Heap} {tab : IncidentTable}
  {I J : Inputs} {K : Finset Point} {u : Name} {t : Params} {d : Bool}
  {lo p hi : Loc} {cuts : Finset Cut}

theorem ownerSites_small (graph : Graph x r h) (o : OwnerRec) : (ownerSites x o).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i mi j mj
  simp only [ownerSites,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at mi mj
  obtain ⟨z,⟨m,a⟩,rfl⟩ := mi
  obtain ⟨w,⟨n,b⟩,rfl⟩ := mj
  exact (site_owner_apart graph m a n b).2.mpr rfl

theorem originSites_small (live : LiveGraph x r h g tab) {v : Loc} (mv : v ∈ x.all)
    (high : Bool) : (originSites x v high).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i mi j mj
  simp only [originSites,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at mi mj
  obtain ⟨z,⟨m,a⟩,rfl⟩ := mi
  obtain ⟨w,⟨n,b⟩,rfl⟩ := mj
  have exactAt := live.origins v mv high
  exact Option.some.inj (((exactAt _).mpr ⟨z,m,a,rfl⟩).symm.trans ((exactAt _).mpr ⟨w,n,b,rfl⟩))

private theorem group_bound {α : Type} {s : Finset α} {f : α → Finset ℕ} {a b : ℕ}
    (size : s.card ≤ a) (per : ∀ i ∈ s, (f i).card ≤ b) : (s.biUnion f).card ≤ a*b := by
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_sum per).trans ?_
  simpa using Nat.mul_le_mul_right b size

theorem damageSites_card (live : LiveGraph x r h g tab) (logic : Logical x I K u)
    (lane : [lo,p,hi] ⊆ x.lane d) (subset : cuts ⊆ (x.cuts d).toFinset)
    (few : cuts.card ≤ 3) : (damageSites x d lo p hi cuts).card ≤ 32 := by
  have short : [lo,p] ⊆ [lo,p,hi] := by simp
  unfold damageSites localSites
  apply (Finset.card_union_le ..).trans
  refine Nat.add_le_add (show _ ≤ 20 from ?_) (show _ ≤ 12 from ?_)
  · apply (Finset.card_union_le ..).trans
    refine Nat.add_le_add (show _ ≤ 12 from ?_) (show _ ≤ 8 from ?_)
    · apply (Finset.card_union_le ..).trans
      refine Nat.add_le_add (show _ ≤ 6 from ?_) (show _ ≤ 6 from ?_)
      · exact group_bound (b:=1) (damageOwners_card live.graph logic ..)
          (fun o _ => ownerSites_small live.graph o)
      apply group_bound (a:=3) (b:=2) (List.toFinset_card_le _)
      intro v m
      have small := originSites_small live (inAll (lane (List.mem_toFinset.mp m)))
      exact (Finset.card_union_le ..).trans (Nat.add_le_add (small true) (small false))
    apply group_bound (a:=2) (b:=4) (List.toFinset_card_le _)
    exact fun v m => hit_capacity (live.hits.segment d v (lane (short (List.mem_toFinset.mp m))))
  exact group_bound (b:=4) few (fun c m =>
    hit_capacity (live.hits.shortcut d c (List.mem_toFinset.mp (subset m))))

theorem affected_card (live : LiveGraph x r h g tab) (logic : Logical x I K u)
    (dir : Direction t J x d) (lane : [lo,p,hi] ⊆ x.lane d) (view : SpliceView) :
    (damageSites x d lo p hi (cutsNear x t J d view)).card ≤ 32 :=
  damageSites_card live logic lane (Finset.filter_subset ..) (cutsNear_card live.graph dir view)

end DCH.Unified.Merger.DisjointCoreWindow

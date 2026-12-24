module
public import DCH.Unified.Merger.DisjointCoreWindow.LinkPacket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

variable {x : Data} {a : Anchors} {r : ℕ} {h g k : Heap} {base tab : IncidentTable}
  {dead : Finset ℕ} {b : Bool} {lo hi v : Loc}

theorem outside_pivot (live : LiveGraph x r h g base)
    (log : ReleaseLog x g base ∅ k tab dead)
    (mp : a.pivot ∈ x.all) (mv : v ∈ x.all) (ne : v ≠ a.pivot) :
    (pins v).live (stripped a (tab a.pivot) k) := by
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have off (w) (m : w ∈ x.all) (z) (n : z ∈ x.all) :=
    nd.2.1.1.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (List.mem_map_of_mem n)
  have diff (w) (m : w ∈ x.all) (z) (n : z ∈ x.all) :=
    nd.2.1.1.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem m)) _ (List.mem_map_of_mem n)
  have loc : v.addr ≠ a.pivot.addr := fun e =>
    ne (List.inj_on_of_nodup_map nd.2.1.1.1.1 mv mp e)
  have node : v.node ≠ a.pivot.node := fun e => ne ((nodeInj live.graph mv mp).mp e)
  have fresh {i} (m : i ∈ x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node) :
      i ≠ (tab a.pivot).addr := by
    have mem : i ∈ h := by
      rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
      exact .tail _ (List.mem_append_left _ (List.mem_append_left _ m))
    exact fun e => log.fresh live _ mp (e ▸ mem)
  obtain ⟨⟨⟨_,lk,_⟩,_⟩,_,rd,_⟩ := (log.state live).paths v mv
  simp only [Pair.live,pins,stripped,Anchors.rest,Finmap.mem_erase]
  exact ⟨⟨loc,(live.graph.separate mv mp).1,off _ mv _ mp,
    fresh (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mv))),
    Finmap.mem_of_lookup_eq_some lk⟩,
    (off _ mp _ mv).symm,(diff _ mp _ mv).symm,node,
    fresh (List.mem_append_right _ (List.mem_map_of_mem mv)),Finmap.mem_of_lookup_eq_some rd⟩

theorem surviving_neighbors (live : LiveGraph x r h g base)
    (log : ReleaseLog x g base ∅ k tab dead)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    (pins lo).live (stripped a (tab a.pivot) k) ∧
      (pins hi).live (stripped a (tab a.pivot) k) := by
  obtain ⟨l,r,span⟩ := n.span
  have sub : x.lane b ⊆ x.all := fun _ m => inAll m
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have simple : (x.lane b).Nodup := by
    have all := List.Nodup.of_map Loc.addr nd.2.1.1.1.1
    cases b
    · exact (List.nodup_append.mp all).1
    exact (List.nodup_append.mp all).2.1
  rw [span] at simple
  have triple := (List.nodup_append.mp simple).2.1
  have first := (List.nodup_cons.mp triple).1
  have second := (List.nodup_cons.mp (List.nodup_cons.mp triple).2).1
  have mp : a.pivot ∈ x.all := sub (by simp [span])
  exact ⟨outside_pivot live log mp (sub (by simp [span])) (fun e => first (by rw [e];simp)),
    outside_pivot live log mp (sub (by simp [span])) (fun e => second (by rw [e];simp))⟩

end DCH.Unified.Merger.DisjointCoreWindow

module
public import DCH.Unified.Merger.DisjointCoreCreate.ArchiveSize
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Filter
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Name Split values Returned)
namespace Archive

variable {I : Inputs} {x : Data} {h : Heap} {u : Name}

theorem accounting (ss : List SiteData)
    (empty : ∀ s ∈ ss, ∀ o ∈ s.owner, s.inner = []) :
    slots ss = slots (ordinary ss) + (ss.filterMap SiteData.owner).length := by
  induction ss with
  | nil => simp [slots,ordinary]
  | cons s ss ih =>
    specialize ih (fun _ m => empty _ (.tail _ m))
    cases eq : s.owner with
    | none =>
      simp [slots,ordinary,eq] at ih ⊢
      omega
    | some o =>
      have nil := empty s List.mem_cons_self o eq
      simp [slots,ordinary,eq,nil] at ih ⊢
      omega

theorem Indexed.capacity (a : Indexed x I) (legal : I.Legal) (body : Assembled x h)
    (src : ∀ b, (x.lane b).map Loc.point = source I ∅ b) :
    slots x.both ≤ 120*volume I := by
  have len := a.edges.length_eq
  rw [ownerPairs,List.length_map] at len
  have hull : x.hull.length ≤ x.all.length := by
    have sub : (ids x.hull).toFinset ⊆ (ids x.all).toFinset :=
      fun _ m => List.mem_toFinset.mpr ((List.map_subset _ body.hull) (List.mem_toFinset.mp m))
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rwa [ids,List.toFinset_card_of_nodup body.simple,List.length_map,ids,List.length_map] at le
  have input : x.all.length ≤ 8*volume I := by
    have l := congrArg List.length (src false)
    have r := congrArg List.length (src true)
    simp [source,wrap] at l r
    rw [Data.all,List.length_append,volume];omega
  have add : slots (ordinary x.both) =
      slots (ordinary (x.archive false)) + slots (ordinary (x.archive true)) := by
    simp [slots,ordinary,Data.both];omega
  rw [accounting x.both (fun s m o n => (a.partners s m o n).empty),add,len]
  have := mixed_length x.hull
  have left := a.ordinary_size legal false
  have right := a.ordinary_size legal true
  omega

theorem Indexed.finish {d : Directory} {f : Heap} {s : Bank}
    (a : Indexed x I) (legal : I.Legal) (body : Assembled x h)
    (projection : ∀ᶠ p in levels, Bridge.Projection x I (painted p I ∅) p)
    (sym : x.hull.map Loc.point = hull I) (src : ∀ b, (x.lane b).map Loc.point = source I ∅ b)
    (names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I ∅ p),
      v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = u p)
    (order : PublicOrder x.hull I u) (part : Split s.heap h f) (heads : Heads (small s) x)
    (base : Bases d I x h) (dir : DirStored10 d f I.points) (trees : InitialTrees x)
    (hits : OriginalHits x) :
    ∃ t r g w, finishCoreRoutine.Runs s t w (C_core*volume I+f.keys.card) ∧
      (small t).reg 9 = .ptr r ∧ Published d I u x r g ∧
      Returned (values d I ∅ u) t.heap g f ((small t).reg 0) I.visible ∧
      w + charge I x ≤ C_core*volume I := by
  have bound := a.capacity legal body src
  have logic := a.logical legal body projection sym src names order (by omega) hits
  exact finishCore_runs part body heads logic base dir trees

end Archive
end DCH.Unified.Merger.DisjointCoreCreate

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecReveal
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewRefresh
import Mathlib.Tactic

/-! Lift a canonical incoming window to its physical view and recover a canonical overlay after the selective passes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open SpineCore.Extract
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}

open SpineBack SpineCore.Init ArchivePath
variable {w : SpineBack.Window}

theorem packed_incoming (live : LiveGraph x root base outer tab)
    (entry : Incoming x tab w I K root outer logical)
    (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (old : Packed D outer g) (mask : Packed D logical actual)
    (clear : ∀ d, w.dirty d = []) : Incoming x tab w I K root g actual := by
  have a := entry.normalized
  simp only [SpineBack.Window.clean,SpineBack.Window.touched,clear,List.nil_append,Wipe.wipe,
    List.foldl_nil] at a
  have off (i) (m : i ∈ area x) : actual.lookup i = logical.lookup i :=
    mask.keep (off_area live.graph loc m)
  have cache (v) (m : v ∈ x.all) : actual.lookup v.cache = logical.lookup v.cache :=
    off _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m)))
  have site (z) (m : z ∈ x.both) (i) (n : i ∈ z.ids) : actual.lookup i = logical.lookup i :=
    off _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,n⟩))
  have along (is : List ℕ) (sub : is ⊆ (spine x).map SiteData.addr)
      (walk : line logical is) : line actual is := by
    have same (i) (m : i ∈ is) : actual.lookup i = logical.lookup i := by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (sub m)
      exact site z ((spine_scan x).sub mz) _ (by simp [SiteData.ids])
    exact ⟨walk.1.move (fun i m _ rd => ⟨_,(same i m).trans rd,rfl⟩),
      walk.2.move (fun i m _ rd => ⟨_,(same i (List.mem_reverse.mp m)).trans rd,rfl⟩)⟩
  constructor
  · intro d
    simp [clear,Wipe.Route]
  simp only [SpineBack.Window.clean,SpineBack.Window.touched,clear,List.nil_append,Wipe.wipe,
    List.foldl_nil]
  refine ⟨⟨a.order,a.lanes,a.paths,?_,?_,?_,?_,?_⟩,
    projected_mask live a.toMask loc old mask,?_,along _ ?_ a.outer,along _ ?_ a.inner⟩
  · intro o m high no other
    obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
    rw [site z mz _ (by simp [SiteData.ids,own])]
    exact a.owners _ m high no other
  · intro d c mc l r br q lk
    have m : c ∈ x.cuts false ++ x.cuts true := Cut.both mc
    have eq := off _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨c,m,List.mem_cons_self⟩)))
    exact a.ends d c mc l r br q (eq.symm.trans lk)
  · intro v mv
    rw [cache v mv];exact a.caches _ mv
  · exact a.support.mono (fun _ p => p.move cache)
  · filter_upwards [a.pins] with t p
    intro d P v mv pin range forward z mz between
    unfold Extract.Pin
    rw [cache _ (inAll mv)]
    exact p d P _ mv pin range forward z mz between
  · refine (mask.keep ?_).trans a.header
    intro m
    exact (List.nodup_cons.mp live.graph.unique).1
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (loc _ m)))))
  · intro i m
    simp only [a.order,Slice.full,SpineBack.Window.left,SpineBack.Window.right,
      List.map_append,List.mem_append] at m ⊢
    tauto
  intro i m
  simp only [a.order,Slice.full,SpineBack.Window.fresh,List.map_append,List.mem_append] at m ⊢
  tauto

theorem interior (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (shelter : ∀ d, ∀ v ∈ x.lane d, D v.addr → SpineFront.Sheltered (x.lane d) v)
    (i) (m : D i) : Interior x i := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (loc _ m)
  obtain ⟨b,n⟩ : ∃ b, v ∈ x.lane b :=
    (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨pre,p,q,tail,eq,rest⟩ := shelter _ _ n m
  exact ⟨b,pre,p,v,q,tail,eq,rfl,rest⟩

theorem deep_of_interior (m : Interior x i) : Deep x i := m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchiveLive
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

namespace ArchivePath

def affectedPorts : List Port :=
  [78,79,80,81,82,83,84,85,86,87,96,97,98,99,100,101,102,103,104,105,
    114,115,120,121,122,123]
def sitePorts : List Port := ports.map (fun j => Fin.castAdd 89 (headerPort j)) ++ affectedPorts

theorem ports_safe : ∀ j ∈ sitePorts, 5 ≤ j.val := by decide

variable {D : Directory} {r cost : ℕ} {I : Inputs} {K : Finset Point} {u : Name}
  {b : Bool} {p : Point} {h f : Heap} {s : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem loaded_sites (s : Store R_win 10) :
    sitePorts.map (windowBank s).reg = ports.map (fun j => (mainBank s).reg (headerPort j)) ++
      windowResults (hitBank (detailBank s)) := rfl

theorem port_selection (i : ℕ) :
    Word.ptr i ∈ sitePorts.map (windowBank s).reg ↔ selected s i := by
  rw [loaded_sites,List.mem_append,List.mem_map,selected]
  simp only [all_ports,true_and]

theorem subset_slots (v : Store 54 10) : windowResults v ⊆ siteResults v :=
  by
    intro w m
    simp only [windowResults,siteResults,List.mem_append] at m ⊢
    exact m.imp (fun n => n.imp (List.mem_of_mem_drop) (List.mem_of_mem_drop)) (fun n => end_subset _ n)

theorem member_of_affected {v : Loc} {i : ℕ} (m : affected x v i) :
    i ∈ both (archives x) := by
  rw [both_eq]
  rcases m with ⟨z,m,_,rfl⟩|hit|⟨_,_,hit⟩
  · exact List.mem_map_of_mem m
  all_goals
    obtain ⟨z,m,rfl,_⟩ := mem_hitList.mp hit
    exact (both_eq x) ▸ member_iff.mpr ⟨_,List.mem_map_of_mem m⟩

theorem member_of_wing {v : Loc} {i : ℕ} {east : Bool} (m : wingAffected x east v i) :
    i ∈ both (archives x) := by
  rcases m with a|⟨_,a⟩|⟨_,_,hit⟩
  · exact member_of_affected (v:=v) (.inl a)
  · exact member_of_affected (v:=v) (.inr (.inl a))
  obtain ⟨z,m,rfl,_⟩ := mem_hitList.mp hit
  exact member_iff.mpr ⟨_,List.mem_map_of_mem m⟩

theorem port_input (stage : OwnerStage D r I K u cost b p pkt h f x a lo hi s) :
    ∀ j ∈ sitePorts, (windowBank s).reg j = .nil ∨
      ∃ i ∈ both (archives x), (windowBank s).reg j = .ptr i := by
  intro j m
  have mem := List.mem_map_of_mem (f:=(windowBank s).reg) m
  have arm : ∃ q, (windowBank s).reg j = optPtr q := by
    rw [loaded_sites,List.mem_append] at mem
    rcases mem with e|e
    · obtain ⟨d,_,e⟩ := List.mem_map.mp e
      obtain ⟨w,k⟩ := stage.readback.1 d
      rw [← e]
      rcases k with ⟨_,nil⟩|⟨z,_,_,_,_,ptr⟩
      · exact ⟨none,nil⟩
      exact ⟨some _,ptr⟩
    obtain ⟨v,data,eq⟩ := stage.readback.2
    obtain ⟨_,read,_⟩ := data.affected
    have same : (hitBank (detailBank s)).reg = (hitBank v).reg := by
      unfold hitBank rightStore Store.extra;rw [eq]
    have hit := subset_slots _ e
    unfold siteResults at hit
    rw [same] at hit
    change _ ∈ siteResults (hitBank v) at hit
    rw [read.words] at hit
    simp only [slotValues,List.mem_append,List.mem_map] at hit
    rcases hit with (⟨q,_,u⟩|⟨q,_,u⟩)|⟨q,_,u⟩ <;> exact ⟨q,u.symm⟩
  obtain ⟨_|i,eq⟩ := arm
  · exact .inl eq
  have ptr : (windowBank s).reg j = .ptr i := eq
  refine .inr ⟨i,?_,ptr⟩
  rw [ptr,port_selection,stage.selection] at mem
  rcases mem with ⟨z,m,_,_,_,rfl⟩|m|m|m
  · rw [both_eq];exact List.mem_map_of_mem m
  · exact member_of_wing m
  · exact member_of_affected m
  exact member_of_wing m

theorem prune_eq (s : Store R_win 10) (x : Data) (b : Bool) :
    prune (archives x) (sitePorts.map (windowBank s).reg) b =
      (exterior s (x.archive b)).map SiteData.addr := by
  rw [prune,archives,List.filter_map]
  simp only [Function.comp_def,port_selection,exterior]

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow

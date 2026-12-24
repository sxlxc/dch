module
public import DCH.Unified.Merger.SpineFront.DeleteOrder
public import DCH.Unified.Merger.SpineFront.GuardPins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p [] h f s owned ext x a lo hi rows l r)
variable {y : Data} {d : Bool} {v w : Loc} {c : Cut}
  (out : Forecast x y I J K G b false a lo hi [] [])

include post out
theorem Forecast.delete_pins (guards : GuardUpdate I J K G b false []) :
    SurvivingCutPins y (retarget ext lo a.pivot hi lo.cache hi.cache) := by
  have rows := guards _ _ _ _ _ _ _ out post.exterior.cuts (fun _ _ mc => post.definitions mc)
  have eq : repaired ext lo a.pivot hi [] = retarget ext lo a.pivot hi lo.cache hi.cache := rfl
  rw [←eq]
  refine Forecast.guards rows ?_ (fun _ _ _ _ _ h => h)
  intro d v mv
  obtain ⟨_,lk,ptr⟩ := (post.cache (inAll ((out.delete_mem post).mp mv).1)).2
  obtain ⟨_,rd,_,_,same,_⟩ := retarget_read lk lo a.pivot hi lo hi
  exact ⟨_,rd,same.trans ptr⟩

end DCH.Unified.Merger.SpineFront

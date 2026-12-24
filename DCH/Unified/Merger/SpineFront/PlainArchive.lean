module
public import DCH.Unified.Merger.SpineFront.OuterPayload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
include out
theorem Edited.plain_eq {data' : Data} (eq : data'.archive = outerSites x lo a.pivot hi (ids rows)) :
    data'.both.filter (fun z => z.owner.isNone) = ext_plain x rows := by
  obtain ⟨_,_,slab⟩ := out.slab
  obtain ⟨_,_,_,live,_⟩ := slab.input
  have nd := ArchivePath.unique live.graph
  rw [both_eq] at nd
  have both : data'.both = x.both.filter (fun z =>
      decide (¬Sweep.Want x lo a.pivot hi (ids rows) z.addr)) := by
    simp [Data.both,eq,outerSites]
  rw [both,List.filter_filter,ext_plain,remainder,List.filter_filter]
  apply List.filter_congr
  intro z m
  cases e : z.owner with
  | some o => simp
  | none =>
    have off : z.addr ∉ Crossing.selected x lo a.pivot hi := by
      intro n
      obtain ⟨w,mw,o,own,_,addr⟩ := ownerSites_iff.mp n
      obtain rfl := List.inj_on_of_nodup_map nd m mw addr
      change z.owner = some o at own
      rw [e] at own;contradiction
    simp [Sweep.Want,off,ids]

theorem Edited.contiguous :
    ∃ pre post, SpineCore.spine x = pre ++ (rows.map Prod.snd ++ post) := by
  obtain ⟨_,_,slab⟩ := out.slab
  obtain ⟨_,_,_,_,_,_,_,_,aligned⟩ := slab.witness.exists
  exact aligned.contiguous

end DCH.Unified.Merger.SpineFront

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphBlock
import Mathlib.Tactic

/-! The ownership walk of either physical archive follows exactly its site inventory. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}

variable {ss : List SiteData}

theorem stack (res : Resident x h d) (sub : HeapSub g h)
    (inv : Inventory g (ss.flatMap SiteData.ids)) (inc : ss ⊆ x.archive d)
    (hd : ∀ (i : ℕ) (hi : i < ss.length), ∃ p, h.lookup ss[i].addr =
      some (siteRow ss[i] p (next (ss.map SiteData.addr) i))) :
    sites.owns (front (ss.map SiteData.addr)) g := by
  induction ss generalizing g with
  | nil =>
    rw [empty inv]
    exact Chain.nil
  | cons z ss ih =>
    have eq : z.ids = z.addr :: z.ids.tail := by simp [SiteData.ids]
    have count : Inventory g (z.ids.tail ++ z.addr :: ss.flatMap SiteData.ids) := by
      apply inv.reorder
      rw [List.flatMap_cons]
      exact (show (z.ids ++ ss.flatMap SiteData.ids).Perm
        (z.addr :: (z.ids.tail ++ ss.flatMap SiteData.ids)) by
          simpa only [←List.cons_append] using (List.Perm.of_eq eq).append_right
            (ss.flatMap SiteData.ids)).trans List.perm_middle.symm
    obtain ⟨y,k,part,y₀,k₀⟩ := count.split
    obtain ⟨p,lk⟩ := hd 0 (by simp)
    have rd : h.lookup z.addr = some (siteRow z p (front (ss.map SiteData.addr))) := by
      simpa [next,front,show ss[0]? = ss.head? by cases ss <;> rfl] using lk
    obtain ⟨t,back,fr,st,inv⟩ := peel k₀ (split_right sub part) rd
    have top := block res (inc List.mem_cons_self) (split_left sub part) y₀
    have rest := ih st inv (fun _ m => inc (.tail _ m)) (by
      intro i hi
      obtain ⟨p,l⟩ := hd (i+1) (by simpa using hi)
      exact ⟨p,by simpa [next] using l⟩)
    have sep := part.sep
    rw [part.eq,back]
    rw [back] at sep
    exact Chain.cons (top.own _ _) rest fr sep

theorem store (res : ∀ d, Resident x h d) : Reown.Sites x h := by
  intro d g sub inv
  exact stack (res d) sub inv (List.Subset.refl _) (fun i hi => ⟨_,((res d).rows i hi).1⟩)

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish

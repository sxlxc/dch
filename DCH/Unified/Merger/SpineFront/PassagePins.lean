module
public import DCH.Unified.Merger.SpineFront.PassageTarget
import Mathlib.Tactic

/-! The two writes affect only guard fields and refer only to surviving cuts. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

theorem Adjusted.pins {y : Data} {g k : Heap} {lo p hi : Loc} {vs : List Loc}
    (a : Adjusted y g lo p hi vs)
    (caches : ∀ d, ∀ v ∈ y.lane d, LiveCache k v)
    (keep : ∀ d, ∀ c ∈ y.cuts d, ∀ v w, PinnedRow g c v w → PinnedRow k c v w) :
    SurvivingCutPins y (patch k lo p hi vs) := by
  intro d c mc
  obtain ⟨l,r,br,defn,head⟩ := a.rows keep d c mc
  have live (v) (m : v ∈ y.lane d) : LiveCache (patch k lo p hi vs) v := by
    obtain ⟨_,lk,six⟩ := caches _ _ m
    obtain ⟨_,get,same,_⟩ := read lk lo p hi vs
    exact ⟨_,get,(same 6 (by decide) (by decide)).trans six⟩
  obtain ⟨_,lv,cv⟩ := live _ br.left
  obtain ⟨_,lw,cw⟩ := live _ br.right
  exact ⟨defn,l,r,br,⟨_,_,lv,lw,cv,cw⟩,head⟩

def Live (k : Heap) (lo p hi : Loc) (vs : List Loc) :=
  ∀ d, ∀ i ∈ target p (picked lo p hi vs d), i ∈ k

end Passage
open Passage
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out

theorem Forecast.writable (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (marked : ∃ us : List Loc, vs = us.map (assigned x lo a.pivot hi))
    {k : Heap} (pins : SurvivingCutPins y (patch k lo a.pivot hi vs)) :
    Passage.Live k lo a.pivot hi vs := by
  intro d i hit
  obtain ⟨owner,exists_⟩ := target_some.mp hit
  obtain ⟨q,vir⟩ := Option.ne_none_iff_exists'.mp exists_
  obtain ⟨u,v,pair,turn,_⟩ := picked_hit vir
  obtain ⟨w,mw,yes⟩ : ∃ w ∈ lo :: vs ++ [hi], w.shortcut = some i := by
    cases d
    · exact ⟨v,pair.mem.2,(show v.shortcut = a.pivot.shortcut from turn.2).trans owner⟩
    exact ⟨u,pair.mem.1,(show u.shortcut = a.pivot.shortcut from turn.1).trans owner⟩
  obtain ⟨_,_,_,span⟩ := out.span
  have m : w ∈ y.lane b := by simp [span] at mw ⊢;tauto
  obtain ⟨z,mz,rfl⟩ := out.targets post edit pts marked b w m i yes
  obtain ⟨_,_,_,_,_,_,rd,_⟩ := pins b z mz
  rw [←Finmap.mem_keys,←patch_keys (lo:=lo) (p:=a.pivot) (hi:=hi) (vs:=vs),Finmap.mem_keys]
  exact Finmap.mem_of_lookup_eq_some rd

end DCH.Unified.Merger.SpineFront

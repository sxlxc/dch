module
public import DCH.Unified.Merger.SpineFront.FlipBank
public import DCH.Unified.Merger.SpineFront.GuardChoice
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
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b true p xs h f (low s) owned ext x a lo hi rows l r)

variable {l₀ c n : Row} (rd : FlipCells a ext l₀ c n)
  {y : Data} (out : Forecast x y I J K G b true a lo hi xs [single x a lo hi])

def lowered (ext : Heap) (x : Data) (a : Anchors) (lo hi : Loc) (l c n : Row) :=
  flipHeap ext a l c n (flipWord x a lo hi)

theorem poke_same {i} {g k : Heap} (eq : g.lookup i = k.lookup i)
    (p : Option ℕ) (j : Fin 10) (val : Word) :
    (updField g p j val).lookup i = (updField k p j val).lookup i := by
  by_cases e : p = some i
  · subst p;simp only [updField,eq];cases k.lookup i <;> simp [eq]
  rw [updField_lookup_ne _ _ e,updField_lookup_ne _ _ e,eq]

include post rd
theorem PostSlab.flip_cache {v : Loc} (mv : v ∈ x.all) :
    LiveCache (lowered ext x a lo hi l₀ c n) v := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨_,lk,ptr⟩ := (post.cache mv).2
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  unfold lowered flipHeap LiveCache
  rw [Finmap.lookup_insert_of_ne _ (live.graph.separate mp mv).1.symm,
    Finmap.lookup_insert_of_ne _ (TaggedLane.node_apart live.graph mv mp).2]
  by_cases eq : v.cache = a.pivot.cache
  · rw [eq] at lk ⊢
    cases Option.some.inj (lk.symm.trans rd.cacheRead)
    exact ⟨_,Finmap.lookup_insert _,ptr⟩
  exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans lk,ptr⟩

end DCH.Unified.Merger.SpineFront

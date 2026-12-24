module
public import DCH.Unified.Merger.SpineFront.GuardProof
public import DCH.Unified.Merger.SpineFront.PassageRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- Guard obligations only for the actual historical slab and the packet
whose points and shortcut assignments are produced by this edit. -/
def EditGuards (root : ℕ) (u : Name) (h : Heap) (I J : Inputs) (K G : Finset Point) (b flip : Bool) (p : Point) (xs : List Point) :=
  ∀ {f s owned ext x a lo hi rows l r y vs},
    PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r →
    Forecast x y I J K G b flip a lo hi xs vs →
    vs.map Loc.point = packet flip b xs →
    (∃ us : List Loc, vs = us.map (CutList.assigned x lo a.pivot hi)) →
    Passage.Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs

def EditGuardsAt (x : Data) (root : ℕ) (u : Name) (h : Heap) (I J : Inputs) (K G : Finset Point) (b flip : Bool) (p : Point) (xs : List Point) :=
  ∀ {f s owned ext a lo hi rows l r y vs},
    PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r →
    Forecast x y I J K G b flip a lo hi xs vs →
    vs.map Loc.point = packet flip b xs →
    (∃ us : List Loc, vs = us.map (CutList.assigned x lo a.pivot hi)) →
    Passage.Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs

theorem EditGuards.on {root : ℕ} {u : Name} {h : Heap} {I J : Inputs} {K G : Finset Point}
    {b flip : Bool} {p : Point} {xs : List Point}
    (guards : EditGuards root u h I J K G b flip p xs) (x : Data) :
    EditGuardsAt x root u h I J K G b flip p xs :=
  fun post model pts assigned => guards post model pts assigned

theorem deletion_guards {root : ℕ} {u : Name} {h : Heap} {I J : Inputs} {K G : Finset Point} {b : Bool} {p : Point}
    (edit : PerturbedEdit I K b p [] J G false) : EditGuards root u h I J K G b false p [] := by
  intro f s owned ext x a lo hi rows l r y vs post model pts _
  have : vs = [] := List.map_eq_nil_iff.mp pts
  subst vs
  apply model.adjusted post edit rfl
  intro c _ q _ mq
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mq
  exact List.mem_map_of_mem (((model.delete_mem post).mp mv).1)

end DCH.Unified.Merger.SpineFront

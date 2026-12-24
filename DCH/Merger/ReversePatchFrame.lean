module

public import DCH.Merger.ReversePatchThread
import Mathlib.Tactic

/-! Only the last successor link and the first predecessor link of the exterior paths can change. This also covers the header and both empty exteriors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


theorem Path.same (p : Path g l xs r)
    (nx : ∀i∈l::refs xs,h.next i=g.next i)
    (pr : ∀i∈refs xs++[r],h.prev i=g.prev i) : Path h l xs r := by
  induction xs generalizing l with
  | nil =>
    apply path_nil.mpr
    unfold Edge
    rw [nx l List.mem_cons_self,pr r (first_mem [] r)]
    exact path_nil.mp p
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := path_cons.mp p
    refine path_cons.mpr ⟨?_,ih tl (fun i m => nx i (.tail _ m)) (fun i m => pr i (.tail _ m))⟩
    unfold Edge
    rw [nx l List.mem_cons_self,pr (ref x) List.mem_cons_self]
    exact hd

theorem Path.left (p : Path g l xs r) (nd : (l::refs xs).Nodup)
    (nx : ∀i∈l::refs xs,i≠last l xs → h.next i=g.next i)
    (pr : ∀i∈refs xs,h.prev i=g.prev i)
    (seam : Edge h (last l xs) b) : Path h l xs b := by
  induction xs generalizing l with
  | nil => exact path_nil.mpr seam
  | cons x xs ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨hd,tl⟩ := path_cons.mp p
    rw [last_cons] at nx seam
    refine path_cons.mpr ⟨?_,ih tl unique (fun i m => nx i (.tail _ m))
      (fun i m => pr i (.tail _ m)) seam⟩
    have ne : l≠last (ref x) xs := fun eq => off (eq.symm ▸ last_mem (ref x) xs)
    unfold Edge
    rw [nx l List.mem_cons_self ne,pr (ref x) List.mem_cons_self]
    exact hd

theorem Path.right (p : Path g l xs r) (nd : (refs xs++[r]).Nodup)
    (nx : ∀i∈refs xs,h.next i=g.next i)
    (pr : ∀i∈refs xs++[r],i≠first xs r → h.prev i=g.prev i)
    (seam : Edge h a (first xs r)) : Path h a xs r := by
  cases xs with
  | nil => exact path_nil.mpr seam
  | cons x xs =>
    have off := (List.nodup_cons.mp (show (ref x::(refs xs++[r])).Nodup from nd)).1
    refine path_cons.mpr ⟨seam,(path_cons.mp p).2.same nx ?_⟩
    intro i m
    exact pr _ (.tail _ m) (show i≠ref x from fun eq => off (eq ▸ m))

end Links
end DCH.Merger.ReversePatch

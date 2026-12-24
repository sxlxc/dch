module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.WindowPorts
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Sites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DCH.Unified.JoinDelete DisjointCore DisjointCoreWindow SpineBack SpineCore
open SpineCore.Init (ptr)

theorem firstWord_front (l r : List ℕ) : firstWord (front l) (front r) = front (l ++ r) := by
  simp only [front,List.head?_append,optPtr_or]

theorem firstWord_wipe (l : List Loc) (w : Word) :
    firstWord (Init.Ends.first l) w = Wipe.first w l := by
  cases l <;> simp [Init.Ends.first,front,optPtr,firstWord,Wipe.first]

theorem firstWord_pin (l r : List Loc) :
    firstWord (Init.Ends.first l) (Init.Ends.first r) = Init.Ends.first (l ++ r) := by
  simpa only [Init.Ends.first,List.map_append] using firstWord_front (l.map Loc.addr) (r.map Loc.addr)

theorem windowBandStop (w : Window) : ptr w.band.post = front (w.sites.post.tail.map SiteData.addr) := rfl

theorem windowBandHead (w : Window) :
    ptr (w.band.mid ++ w.band.post) =
      firstWord (optPtr w.left.getLast?) (firstWord (front w.fresh) (front w.right)) := by
  have after_ (l : List SiteData) : l.head?.toList ++ l.tail = l := by cases l <;> rfl
  have before (l : List SiteData) :
      front (l.getLast?.toList.map SiteData.addr) = optPtr (l.map SiteData.addr).getLast? := by
    rw [List.getLast?_map]
    cases e : l.getLast? <;> rfl
  simp only [Window.band,List.append_assoc,after_,ptr,List.map_append,←firstWord_front,before,
    Window.left,Window.fresh,Window.right]

end DCH.Unified.Merger.PhysMergerFinal.BackPrep

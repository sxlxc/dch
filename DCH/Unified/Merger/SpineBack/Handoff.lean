module
public import DCH.Unified.Merger.SpineBack.HullMask
public import DCH.Unified.Merger.TwoPhaseEngine.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open ArchivePath Extract
variable {g h k : Heap} {xs : List ℕ} {w : Window} {x : Data} {r : ℕ}

/-- Archive relinking may change fields 0 and 1. Only the two spine ports matter here. -/
def Ports (g h : Heap) (xs : List ℕ) :=
  ∀ i ∈ xs, ∀ a, g.lookup i = some a → ∃ b, h.lookup i = some b ∧ b 7 = a 7 ∧ b 8 = a 8

theorem Ports.move (p : Ports g h xs) (chain : line g xs) : line h xs := by
  constructor
  · apply chain.1.move
    intro i m q lk
    obtain ⟨_,rd,_,same⟩ := p _ m _ lk
    exact ⟨_,rd,same⟩
  apply chain.2.move
  intro i m q lk
  obtain ⟨_,rd,same,_⟩ := p _ (List.mem_reverse.mp m) _ lk
  exact ⟨_,rd,same⟩

theorem threaded {zs} (links : TwoPhaseEngine.Links h zs) :
    line h (zs.map SiteData.addr) := by
  have both (l r : List ℕ) (i : ℕ) (eq : zs.map SiteData.addr = l ++ i::r) :
      ∃ row, h.lookup i = some row ∧ row 7 = optPtr l.getLast? ∧ row 8 = front r := by
    obtain ⟨pre,t,cut,rfl,rem⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨z,post,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rem
    simpa [front] using links pre z post cut
  constructor
  · apply of_links
    intro l i r e
    obtain ⟨_,lk,_,n⟩ := both _ _ _ e
    exact ⟨_,lk,n⟩
  apply of_links
  intro l i r e
  have rev := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at rev
  obtain ⟨_,lk,p,_⟩ := both _ _ _ rev
  exact ⟨_,lk,by simpa only [List.getLast?_reverse,front] using p⟩

structure Handoff (w : Window) (s : State) (r : ℕ) (outer inner : Heap) : Prop where
  root : s.reg 31 = .ptr r
  before : s.reg 7 = optPtr w.left.getLast?
  after : s.reg 6 = front w.right
  exterior : line outer (w.left ++ w.right)
  newSpine : line inner w.fresh

theorem compatible {s : State} {rows : List (Bool × SiteData)}
    (unlinked : Unlinked x r g k w.left xs w.right)
    (saved : Saved s g r w.left xs w.right)
    (out : TwoPhaseEngine.Links h (rows.map Prod.snd))
    (fresh : w.sites.mid = rows.map Prod.snd) : Handoff w s r k h := by
  exact ⟨saved.rootPtr,saved.before,saved.after,unlinked.path,by
    rw [Window.fresh,fresh];exact threaded out⟩

theorem areaSite {i} (n : i ∈ addresses x) : i ∈ area x := by
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp n
  exact List.mem_append_right _ (Pin.site_mem m)

theorem areaCache {v} (m : v ∈ x.all) : v.cache ∈ area x :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))

theorem areaCut {d z} (m : z ∈ x.cuts d) : z.addr ∈ area x :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both m,List.mem_cons_self⟩))

theorem areaOwner {o} (m : o ∈ DisjointCoreFront.owners x) : o.addr ∈ area x := by
  obtain ⟨z,n,e⟩ := List.mem_filterMap.mp m
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,n,by simp [SiteData.ids,e]⟩)

end DCH.Unified.Merger.SpineBack

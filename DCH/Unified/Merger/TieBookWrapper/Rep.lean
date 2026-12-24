module
public import DCH.Unified.Merger.TieBookWrapper.Frames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open Tie.Book (scope mem_scope)
variable {M : DisjointPaddedMerger} {d e : Directory} {dir k r : ℕ} {I : Inputs}
  {loc : LocatorTable} {h c b : Heap} {m u : Name} {w : Word} {H : Finset Point}

def rate (M : DisjointPaddedMerger) := 2*M.C+256

structure Rep (M : DisjointPaddedMerger) (d : Directory) (dir : ℕ) (I : Inputs)
    (loc : LocatorTable) (k : ℕ) (h : Heap) : Prop where
  legal : I.Legal
  parts : ∃ r H u c b w, Tie.Flags I H ∧ M.CoreRep d r I H u k c ∧
    Book (values d I H u) (scope I) loc.locate b w ∧
    c.Disjoint b ∧ dir ∉ c ∪ b ∧ h = (c ∪ b).insert dir (header r w)
  away : ∀ p ∈ I.points, d.base p ∉ h.keys
  valid : loc.Valid I

theorem Book.size {v : Data} (a : Book v (scope I) m b w) : b.keys.card ≤ I.left.length + I.right.length := by
  have sub : b.keys ⊆ I.visible.toFinset.image m := by
    intro i mi
    obtain ⟨p,mp,e⟩ := a.keys.mp mi
    exact Finset.mem_image.mpr ⟨_,mp,e⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans (visibleSize I)))

theorem Book.valid (a : Book (values d I H u) (scope I) m b w)
    (inj : Set.InjOn d.base (↑I.points : Set Point)) : (table m (scope I)).Valid I := by
  intro p mp
  have ex : ∃ q ∈ scope I, m q = m p := ⟨p,mem_scope.mpr mp,rfl⟩
  change (if x : ∃ q ∈ scope I, m q = m p then some x.choose else none) = some p
  rw [dite_eq_left ex]
  obtain ⟨mq,eq⟩ := ex.choose_spec
  obtain ⟨_,_,l⟩ := a.read mq
  obtain ⟨_,_,r⟩ := a.read (mem_scope.mpr mp)
  rw [eq] at l
  exact congrArg some (inj (Tie.visible_point (mem_scope.mp mq)) (Tie.visible_point mp)
    (Word.ptr.inj (congrFun (Option.some.inj (l.symm.trans r)) 0)))

namespace Rep
variable (rep : Rep M d dir I loc k h)
include rep

theorem live : h.keys.card ≤ rate M * volume I := by
  obtain ⟨_,_,_,_,_,_,_,core,book,sep,n,rfl⟩ := rep.parts
  rw [keys_insert_card_of_notMem _ n,rows_union_card sep]
  have a := M.live_space core
  have z := book.size
  rw [rate,Nat.add_mul,Nat.mul_assoc]
  unfold volume at *
  omega

theorem base : (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,_,_,_,_,core,_⟩ := rep.parts
  exact ⟨rep.away,(M.base_disjoint core).2⟩

theorem locator : ∀ p ∈ I.visible, ∃ row, h.lookup (loc.locate p) = some row ∧ row 0 = .ptr (d.base p) := by
  obtain ⟨_,_,_,_,_,_,_,_,book,sep,n,rfl⟩ := rep.parts
  intro p mp
  obtain ⟨_,_,l⟩ := book.read (mem_scope.mpr mp)
  have rd := rightRead sep l
  have ne : loc.locate p ≠ dir := fun e => n (e ▸ Finmap.mem_of_lookup_eq_some rd)
  exact ⟨_,(Finmap.lookup_insert_of_ne _ ne).trans rd,rfl⟩

theorem congr (same : ∀ q ∈ I.points, e.base q = d.base q) : Rep M e dir I loc k h := by
  obtain ⟨r,H,u,c,b,w,flags,core,book,rest⟩ := rep.parts
  refine ⟨rep.legal,⟨r,H,u,c,b,w,flags,M.rep_congr_dir core same,book.congr ?_,rest⟩,
    fun q mq => by rw [same _ mq];exact rep.away _ mq,rep.valid⟩
  intro q mq
  simp only [values,same q (Tie.visible_point (mem_scope.mp mq))]

end Rep

end DCH.Unified.Merger.TieBookWrapper

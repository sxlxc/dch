module

public import DCH.Unified.Merger.SpineFront.FirstLayout
public import DCH.Unified.Merger.SpineFront.EditGuards
public import DCH.Unified.Merger.SpineFront.GuardRows
public import DCH.Unified.Merger.PhysMergerFinal.StaticCore
import Mathlib.Tactic

/-! Readiness for repeated edits. For a newly created merger, the defining
endpoints of all shortcuts are present, and this is enough for every possible
first edit. A pure deletion always has an empty packet. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal
open PointerMachine DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow SpineCore SpineFront
open TieBookWrapper (Heap Name volume Returned values)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

def Guarded (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name) (h : Heap) : Prop :=
  ∀ {b p xs J G flip}, PerturbedEdit I K b p xs J G flip → xs ≠ [] →
    EditGuards r u h I J K G b flip p xs

structure Ready (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (k : ℕ) (h : Heap) : Prop where
  rep : SpineCoreRep D r I K u k h
  guards : Guarded r I K u h

theorem Ready.edit {D r I K u k h b p xs J G flip} (st : Ready D r I K u k h)
    (e : PerturbedEdit I K b p xs J G flip) : EditGuards r u h I J K G b flip p xs := by
  by_cases empty : xs = []
  · subst xs
    cases flip
    · exact deletion_guards e
    cases e
  exact st.guards e empty

theorem guarded_initial {r I u h x} (layout : Layout x r I u h)
    (chords : ∀ b, Chords x b) : Guarded r I ∅ u h := by
  intro b p xs J G flip edit _ f s owned ext y a lo hi rows l right z vs post model pts _
  have same : Layout y r I u h := ⟨post.full (.of_physical layout.physical layout.header),post.logical,post.header⟩
  exact model.adjusted_history post edit pts (historical_of_chords (layout.chords_on same (chords b)))

open StaticCore
theorem createReady_runs {R C : ℕ} (width : R_core ≤ R)
    (allowance : max C_spine_create C_spine ≤ C)
    (d : Directory) (I : Inputs) (s : Store R 10) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, (liftCreate width).Runs s t w (C * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ Ready d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w+k ≤ C * volume I := by
  let e := Fin.castLEEmb width
  let v := RegisterMap.gather e s
  obtain ⟨t,r,u,k,h,w,run,root,rep,out,paid,x,layout,chords⟩ :=
    createSpineCore_with_chords d I v f a b legal heap ds left right na nb
  have cap := Nat.mul_le_mul_right (volume I) ((le_max_left _ _).trans allowance)
  let z := RegisterMap.store e s.reg t
  have reg (i : Fin R_core) : z.reg (e i) = t.reg i := RegisterMap.inside ..
  refine ⟨z,r,u,k,h,w,(lift_runs width run).mono le_rfl (Nat.add_le_add_right cap _),?_,⟨rep,guarded_initial layout chords⟩,?_,paid.trans cap⟩
  · exact (reg ⟨9,by have := hregs;omega⟩).trans root
  change Returned _ t.heap h f (z.reg (e ⟨0,by have := hregs;omega⟩)) _
  rw [reg]; exact out

end DCH.Unified.Merger.PhysMergerFinal

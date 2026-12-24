module

public import DCH.Unified.Merger.DirectLinks.Survive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open MergerReplace.Splice

variable {h : Rows 10} {pre post : List ℕ} {i : ℕ} {w : Word}
    {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point}

theorem around (dll : DLL h 8 9 w (pre ++ i::post)) :
    fieldAt h i 8 = Arena.front pre.reverse w ∧ fieldAt h i 9 = Search.front post := by
  induction pre generalizing w with
  | nil => exact ⟨dll.1,dll.2.1⟩
  | cons j pre ih =>
    obtain ⟨x,y⟩ := ih dll.2.2
    refine ⟨x.trans ?_,y⟩
    rw [List.reverse_cons]
    cases pre.reverse <;> rfl

theorem neighbors (rep : DirectLocatorInv d dir I loc phi h) (m : p ∈ I.visible) :
    ∃ left right, I.visible = left ++ p::right ∧
      fieldAt h (loc.locate p) 8 = Search.back (left.map loc.locate) ∧
      fieldAt h (loc.locate p) 9 = Search.front (right.map loc.locate) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dll,_⟩ := rep.layout
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  rw [e,List.map_append,List.map_cons] at dll
  exact ⟨l,r,e,around dll⟩

theorem remaining (rep : DirectLocatorInv d dir I loc phi h) (m : p ∈ I.visible)
    {g : Rows 10} (hit : ∀ q ∈ I.visible, q ≠ p → loc.locate q ∈ g.keys) :
    Inside g (fieldAt h (loc.locate p) 8) ∧ Inside g (fieldAt h (loc.locate p) 9) := by
  obtain ⟨l,r,e,x,y⟩ := neighbors rep m
  have nd := Tie.Book.nodup I
  rw [e,List.nodup_append,List.nodup_cons] at nd
  have front (xs : List Point) (sub : xs ⊆ I.visible) (miss : p ∉ xs) :
      Inside g (Search.front (xs.map loc.locate)) := by
    cases xs with
    | nil => exact .inl rfl
    | cons q qs =>
      exact .inr ⟨_,hit q (sub (.head _)) (fun eq => miss (eq ▸ List.mem_cons_self)),rfl⟩
  rw [x,y,Search.back,← List.map_reverse]
  refine ⟨front _ ?_ ?_,front _ ?_ nd.2.1.1⟩
  · exact fun _ a => e.symm ▸ List.mem_append_left _ (List.mem_reverse.mp a)
  · exact fun a => nd.2.2 _ (List.mem_reverse.mp a) _ (.head _) rfl
  exact fun _ a => e.symm ▸ List.mem_append_right _ (.tail _ a)

theorem pool (edit : LegalReplace I side p L) (legal : I.Legal) (gone : p ∉ L) :
    (I.replace side p L).points ⊆ I.points ∪ L.toFinset := by
  intro q m
  obtain ⟨j,u⟩ := Tie.side_cases m
  by_cases same : j = side
  · subst j
    obtain ⟨l,r,cut⟩ := Tie.split legal edit gone
    rw [cut.after] at u
    rcases List.mem_append.mp u with x|x
    · rcases List.mem_append.mp x with z|z
      · exact Finset.mem_union_left _ (Tie.side_in (d:=side) (by rw [cut.old];exact List.mem_append_left _ z))
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr z)
    exact Finset.mem_union_left _ (Tie.side_in (d:=side)
      (by rw [cut.old];exact List.mem_append_right _ (.tail _ x)))
  rw [show j = !side by revert same;cases j <;> cases side <;> decide,Solo.other_after] at u
  exact Finset.mem_union_left _ (Tie.side_in u)

end DCH.Unified.Merger.DirectLinks

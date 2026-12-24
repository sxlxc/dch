module
public import DCH.Unified.Merger.TieBookWrapper.Delivery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open Tie.Book (scope mem_scope)
variable {d : Directory} {I : Inputs} {side : Bool} {L : List Point} {p : Point}
local notation "J" => I.replace side p L

theorem afterSub (legal : I.Legal) (edit : LegalReplace I side p L) (gone : p ∉ L) :
    (J).points ⊆ I.points ∪ L.toFinset := by
  obtain ⟨A,B,c⟩ := Tie.split legal edit gone
  intro q mq
  obtain ⟨g,h⟩ := Tie.side_cases mq
  by_cases e : g = side
  · subst g
    rw [c.after] at h
    simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · exact Finset.mem_union_left _ (Tie.side_in (d:=side) (by rw [c.old];simp [h]))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
    exact Finset.mem_union_left _ (Tie.side_in (d:=side) (by rw [c.old];simp [h]))
  exact Finset.mem_union_left _ (Tie.side_in (d:=g) (by
    cases g <;> cases side <;> first | exact h | contradiction))

theorem reportSize (sub : (J).points ⊆ I.points ∪ L.toFinset) :
    (I.report J).length ≤ volume I + L.length := by
  have h : (I.report J).toFinset ⊆ I.points ∪ L.toFinset :=
    fun _ m => sub (Tie.visible_point (List.mem_filter.mp (List.mem_toFinset.mp m)).1)
  have k := Finset.card_le_card h
  rw [List.toFinset_card_of_nodup (Tie.Book.report_nodup ..)] at k
  have z := k.trans ((Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _)
      (List.toFinset_card_le _))) (List.toFinset_card_le _)))
  unfold volume;omega

theorem deliver_runs {s : Mem} {a b f : Heap} {v z : Data} {name : Name}
    (edit : LegalReplace I side p L) (x : Split s.heap a (b ∪ f)) (bf : b.Disjoint f)
    (tape : Tape z a (s.reg 0) (delivered I (J) p)) (book : Book v (scope I) name b (s.reg 5))
    (ptr : s.reg 10 = .ptr (name p)) (base : ∀ q, (z q).base = d.base q)
    (old : (v p).base = d.base p) (same : ∀ q ∈ I.visible, q ≠ p → z q = v q)
    (inj : ∀ q ∈ (J).points, d.base p = d.base q → p = q) :
    ∃ t m, deliver.Runs s t (47*(I.report J).length+37) (s.size+2*(I.report J).length) ∧
      Published z d t f (scope J) m (I.report J) ∧ t.reg 9 = s.reg 9 ∧
      ∀ q ∈ I.visible, q ∈ (J).visible → m q = name q := by
  obtain ⟨n,r,l⟩ := book.read (mem_scope.mpr edit.exposed)
  have mem (q) (mq : q ∈ delivered I (J) p) : q ∈ (J).points := by
    unfold delivered at mq
    split at mq
    · simpa [List.mem_singleton.mp mq]
    exact Tie.visible_point (List.mem_filter.mp mq).1
  have rd := (x.swap bf).1.read l
  obtain ⟨u,go,h,e0,_,e5,e9,e10,nil,test⟩ := probe_runs ptr rd (congrArg Word.ptr old)
    (tapeFront tape x base) (fun q mq => inj q (mem q mq)) (.inr rfl) (.inl rfl)
  rw [← e0] at tape
  rw [← e5] at book
  rw [← e10] at ptr
  have sp : Split u.heap a (b ∪ f) := h ▸ x
  have su := go.output_size
  by_cases remains : p ∈ (J).points
  · simp only [delivered,remains,↓reduceIte,List.head?_cons,ne_eq,not_true_eq_false,iff_false] at test
    rw [delivered,ite_eq_left remains] at tape
    obtain ⟨t,r,out,top⟩ := refresh_runs (d:=d) sp bf tape book edit.exposed ptr
      ((base p).trans old.symm) same
    obtain ⟨_,vis,empty⟩ := edit.retained_coordinate remains
    have eq : scope (J) = scope I := by rw [scope,scope,vis]
    rw [eq,empty]
    exact ⟨t,name,(Routine.seq_runs 8 go (ifEq_false (P:=issue) (show u.reg 6 ≠ u.reg 8 by
      rw [nil];exact test) r)).mono (by simp) (by simp;omega),out,top.trans e9,fun _ _ _ => rfl⟩
  rw [delivered,ite_eq_right remains] at tape test
  have diff : (I.report J).head? ≠ some p := fun e =>
    remains (Tie.visible_point (List.mem_filter.mp (List.mem_of_mem_head? e)).1)
  obtain ⟨t,m,r,out,top,keep⟩ := issue_runs edit remains sp bf tape book ptr base same
  exact ⟨t,m,(Routine.seq_runs 8 go (ifEq_true (Q:=refresh) ((test.mpr diff).trans nil.symm)
    r)).mono (by omega) (by omega),out,top.trans e9,keep⟩

end DCH.Unified.Merger.TieBookWrapper

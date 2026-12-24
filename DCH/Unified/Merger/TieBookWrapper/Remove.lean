module
public import DCH.Unified.Merger.TieBookWrapper.Push
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {v : Data} {S : Set Point} {name : Name} {h f : Heap} {w : Word} {p : Point}

def excise (h : Heap) (i : ℕ) (n b : Option ℕ) :=
  (updField (updField h b 3 (optPtr n)) n 2 (optPtr b)).erase i

def advance (w : Word) (n b : Option ℕ) : Word := if optPtr b = .nil then optPtr n else w

theorem Book.remove (book : Book v S name h w) (mp : p ∈ S) :
    ∃ n b, h.lookup (name p) = some (cell v p n b) ∧
      (∀ i, b = some i → i ∈ h) ∧ (∀ i, n = some i → i ∈ h) ∧
      Book v (S \ {p}) name (excise h (name p) n b) (advance w n b) := by
  obtain ⟨xs,d,rfl,m⟩ := book
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ((m (name p) p).mpr ⟨mp,rfl⟩)
  have l := d.lookup_at (i:=A.length) (by simp)
  have row : (A ++ (name p,p)::B)[A.length]'(by simp) = (name p,p) := by simp
  have next : (A ++ (name p,p)::B)[A.length+1]?.map Prod.fst = hd B := by
    cases B <;> simp [hd]
  have prev : (if _ : A.length = 0 then none else
      some (A ++ (name p,p)::B)[A.length-1].1) = lastId A := by
    split
    · rename_i e; simp [lastId,List.length_eq_zero_iff.mp e]
    · rename_i nz
      have ne : A ≠ [] := fun e => nz (by rw [e];rfl)
      rw [List.getElem_append_left (by omega)]
      simp [lastId,List.getLast?_eq_getLast_of_ne_nil ne,List.getLast_eq_getElem]
  rw [row,next,prev] at l
  have nd := d.keys_eq.2
  rw [List.map_append,List.map_cons,List.nodup_append] at nd
  have absent : name p ∉ (A ++ B).map Prod.fst := by
    rw [List.map_append,List.mem_append,not_or]
    exact ⟨fun a => nd.2.2 _ a _ (.head _) rfl,(List.nodup_cons.mp nd.2.1).1⟩
  refine ⟨hd B,lastId A,l,?_,?_,A++B,unlink3 (setNext v) (setPrev v) d,?_,?_⟩
  · intro i eq
    rw [← Finmap.mem_keys,d.keys_eq.1,List.mem_toFinset,List.map_append]
    exact List.mem_append_left _ (List.mem_of_mem_getLast? (by rw [List.getLast?_map];exact eq))
  · intro i eq
    rw [← Finmap.mem_keys,d.keys_eq.1,List.mem_toFinset,List.map_append,List.map_cons]
    exact List.mem_append_right _ (.tail _ (List.mem_of_mem_head? (by rw [List.head?_map];exact eq)))
  · by_cases e : A = []
    · subst A; rfl
    have no : optPtr (lastId A) ≠ .nil := by
      simp [lastId,List.getLast?_eq_getLast_of_ne_nil e,optPtr]
    rw [advance,ite_eq_right no]; cases A <;> first | contradiction | rfl
  intro i q
  have rel := m i q
  simp only [List.mem_append,List.mem_cons,Prod.mk.injEq] at rel
  constructor
  · intro mq
    have old := rel.mp (by rw [List.mem_append] at mq;tauto)
    refine ⟨⟨old.1,?_⟩,old.2⟩
    rintro (rfl : q = p)
    exact absent (List.mem_map.mpr ⟨_,mq,old.2⟩)
  rintro ⟨⟨mq,ne⟩,eq⟩
  rw [List.mem_append]
  have diff : q ≠ p := ne
  exact (rel.mpr ⟨mq,eq⟩).imp_right (fun u => u.resolve_left (fun z => diff z.2))

end DCH.Unified.Merger.TieBookWrapper

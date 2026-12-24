module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreSites
import Mathlib.Tactic

/-! Count and fill arbitrary vacancies in the four reverse-hit fields. Erasing a site need not preserve a packed prefix. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

structure Layout where
  index : Loc → ℕ
  cut : ℕ → Bool
  mutable : ℕ → Prop


variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

def fields (M : Layout) (i : ℕ) := if M.cut i then cutFields else edgeFields
def cell (w : Word) : List Word := if w = .nil then [] else [w]
def four (f : Fin 4 → Fin 10) (r : Row) :=
  cell (r (f 0)) ++ cell (r (f 1)) ++ cell (r (f 2)) ++ cell (r (f 3))
def busy (M : Layout) (h : Heap) (i : ℕ) :=
  ((h.lookup i).map (four (fields M i))).getD []

theorem fields_inj (M : Layout) (i : ℕ) : Function.Injective (fields M i) := by
  unfold fields
  split
  · exact fun {_ _} => (by decide : ∀ a b, cutFields a = cutFields b → a = b) _ _
  exact fun {_ _} => (by decide : ∀ a b, edgeFields a = edgeFields b → a = b) _ _

theorem four_space {f : Fin 4 → Fin 10} (cap : (four f r).length < 4) :
    ∃ k, (∀ j < k, r (f j) ≠ .nil) ∧ r (f k) = .nil := by
  by_cases zero : r (f 0) = .nil
  · exact ⟨0,fun _ p => False.elim (by omega),zero⟩
  by_cases one : r (f 1) = .nil
  · exact ⟨1,fun j p => by rw [show j = 0 by omega];exact zero,one⟩
  by_cases two : r (f 2) = .nil
  · refine ⟨2,?_,two⟩
    intro j p
    fin_cases j <;> first | exact zero | exact one | contradiction
  by_cases three : r (f 3) = .nil
  · refine ⟨3,?_,three⟩
    intro j p
    fin_cases j <;> first | exact zero | exact one | exact two | contradiction
  simp [four,cell,zero,one,two,three] at cap

theorem newly {f : Fin 4 → Fin 10} {a : Fin 4} (inj : Function.Injective f)
    (free : r (f a) = .nil) :
    (four f (Function.update r (f a) (.ptr n))).Perm (.ptr n :: four f r) := by
  have same (j) : Function.update r (f a) (.ptr n) (f j) =
      if j = a then .ptr n else r (f j) := by simp [Function.update_apply,inj.eq_iff]
  unfold four
  simp only [same]
  have empty : cell (r (f a)) = [] := by simp [free,cell]
  have ins : cell (.ptr n) = [.ptr n] := rfl
  fin_cases a
  · change cell (r (f 0)) = [] at empty
    simp +decide [ins,empty]
  · change cell (r (f 1)) = [] at empty
    simp +decide [ins,empty]
  · change cell (r (f 2)) = [] at empty
    simpa +decide [ins,empty] using List.perm_middle (a:=Word.ptr n)
      (l₁:=cell (r (f 0)) ++ cell (r (f 1))) (l₂:=cell (r (f 3)))
  change cell (r (f 3)) = [] at empty
  simpa +decide [ins,empty] using List.perm_middle (a:=Word.ptr n)
    (l₁:=cell (r (f 0)) ++ cell (r (f 1)) ++ cell (r (f 2))) (l₂:=[])

def Only (M : Layout) (us : List Reindex.Update) := ∀ u ∈ us, M.mutable u.row
def Books (M : Layout) (h g : Heap) (p : ℕ → List Word) :=
  ∀ i, (busy M g i).Perm (p i ++ busy M h i)

def capacity (M : Layout) (h : Heap) (p : ℕ → List Word) :=
  ∀ i, (busy M h i).length + (p i).length ≤ 4

theorem Books.seq (l : Books M h g p) (r : Books M g k q) :
    Books M h k (fun i => p i ++ q i) := by
  intro i
  have a := (r i).trans ((l i).append_left (q i))
  rw [←List.append_assoc] at a
  exact a.trans (List.perm_append_comm.append_right _)

theorem Books.more (l : Books M h g p) (cap : capacity M h (fun i => p i ++ q i)) :
    capacity M g q := by
  intro i
  have old := cap i
  rw [(l i).length_eq,List.length_append]
  rw [List.length_append] at old
  omega

theorem Books.stay (M : Layout) (h : Heap) : Books M h h (fun _ => []) := fun _ => .refl _

theorem space {i} (usable : M.mutable i) (live : i ∈ h)
    (cap : (busy M h i).length < 4) (n : ℕ) :
    ∃ us, Reindex.Space h (fields M i) i n us ∧ Only M us ∧
      Books M h (Reindex.apply h us) (fun j => if i = j then [.ptr n] else []) := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp live
  simp only [busy,lk,Option.map_some,Option.getD_some] at cap
  obtain ⟨k,used,free⟩ := four_space cap
  refine ⟨_,⟨_,k,lk,used,free,rfl⟩,by simpa [Only],?_⟩
  intro j
  dsimp only
  by_cases same : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [busy,Reindex.apply,List.foldl_cons,List.foldl_nil,updField_lookup_self _ _ lk,
      lk,Option.map_some,Option.getD_some]
    exact newly (fields_inj M i) free
  rw [ite_eq_right same, List.nil_append]
  unfold busy
  rw [Reindex.away (by simp [same])]

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish

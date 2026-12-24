module

public import DCH.Unified.Merger.SmallSideMerger.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine Release
open scoped Classical

/-- Outside the indicated lists the back links are blank. Only locator rows
can use the first three words as pointers. The scan uses words five and six. -/
structure Spare (h : Rows 10) (pool xs vs : List Cell) : Prop where
  low : ∀ i r, h.lookup i = some r → i ∉ pool.map Cell.addr →
    ∀ f : Fin 10, f.val ≤ 2 → ∀ j, r f ≠ .ptr j
  three : ∀ i r, h.lookup i = some r → i ∉ xs.map Cell.addr → r 3 = .nil
  four : ∀ i r, h.lookup i = some r → i ∉ vs.map Cell.addr → r 4 = .nil
  high : ∀ i r, h.lookup i = some r → ∀ f : Fin 10, 7 ≤ f.val → r f = .nil

/-- The published graph has no scratch links, including in hidden occurrences. -/
structure Graph (d : Directory) (I : Inputs) (xs ys vs : List Cell) (h : Rows 10)
    : Prop extends RawGraph d I xs ys vs h where
  prev : Back h 3 .nil xs
  prevHull : Back h 4 .nil vs
  spare : Spare h (xs ++ ys) xs vs
  five : ∀ i r, h.lookup i = some r → i ∉ vs.map Cell.addr → r 5 = .nil
  six : ∀ i r, h.lookup i = some r → r 6 = .nil

variable {d : Directory} {I : Inputs} {xs ys vs : List Cell} {h a : Rows 10}

theorem spare_scan (load : Loaded d I xs ys a) (chg : Changed a h) :
    Spare h (xs ++ ys) [] [] := by
  have row (i) (r) (lk : h.lookup i = some r) :
      (i ∉ (xs ++ ys).map Cell.addr → ∀ f : Fin 10, f.val ≤ 2 → ∀ j, r f ≠ .ptr j) ∧
      r 3 = .nil ∧ r 4 = .nil ∧ ∀ f : Fin 10, 7 ≤ f.val → r f = .nil := by
    have mem : i ∈ a.keys := chg.1 ▸ Finmap.mem_of_lookup_eq_some lk
    obtain ⟨v,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    obtain ⟨u,rd,eq,_⟩ := chg.2 _ _ l
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    have shape : (i ∈ (xs ++ ys).map Cell.addr ∧ ∃ b k n, v = locatorRow b k n) ∨
        ∃ p t, v = pointRow p t := by
      obtain ⟨left,right,rfl,dis,x,y⟩ := load.parts
      have part {g : Rows 10} {cs ps tag} (b : ChainRep d tag ps cs g)
          (inc : cs ⊆ xs ++ ys) (lg : g.lookup i = some v) :
          (i ∈ (xs ++ ys).map Cell.addr ∧ ∃ b k n, v = locatorRow b k n) ∨
          ∃ p t, v = pointRow p t := by
        obtain ⟨c,m,rfl|⟨n,e⟩⟩ := b.cover _ (Finmap.mem_of_lookup_eq_some lg)
        · obtain ⟨k,n,loc,_⟩ := b.rows _ m
          exact .inl ⟨List.mem_map_of_mem (inc m),_,_,_,Option.some.inj (lg.symm.trans loc)⟩
        obtain ⟨k,w,loc,cache⟩ := b.rows _ m
        have key := congrFun (Option.some.inj (e.symm.trans loc)) 2
        simp [locatorRow] at key
        subst i
        exact .inr ⟨_,_,Option.some.inj (lg.symm.trans cache)⟩
      by_cases m : i ∈ right
      · rw [Finmap.lookup_union_left m] at l
        exact part y (List.subset_append_right ..) l
      rw [Finmap.lookup_union_right m] at l
      exact part x (List.subset_append_left ..) l
    rw [eq 3 (by decide) (by decide),eq 4 (by decide) (by decide)]
    rcases shape with ⟨m,b,k,n,rfl⟩|⟨p,t,rfl⟩
    · refine ⟨fun no => (no m).elim,rfl,rfl,?_⟩
      intro f hi
      rw [eq f (by omega) (by omega)]
      fin_cases f <;> first | rfl | contradiction
    refine ⟨?_,rfl,rfl,?_⟩
    · intro _ f lo j
      rw [eq f (by omega) (by omega)]
      fin_cases f <;> simp [pointRow]
    intro f hi
    rw [eq f (by omega) (by omega)]
    fin_cases f <;> first | rfl | contradiction
  exact ⟨fun i r l => (row i r l).1,fun i r l _ => (row i r l).2.1,
    fun i r l _ => (row i r l).2.2.1,fun i r l => (row i r l).2.2.2⟩

end DCH.Unified.Merger.SmallSideMerger

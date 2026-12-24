module

public import DCH.Unified.Merger.SmallSideMerger.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


/-- Either occurrence of a shared coordinate may be its published locator.
The singleton head and the twin field identify both in constant time. -/
def Surviving (I J : Inputs) (old : LocatorTable) (cells : List Cell) :=
  ∀ p ∈ I.visible, p ∈ J.visible → ∃ c ∈ cells, c.point = p ∧ c.addr = old.locate p

def reuse (I : Inputs) (old : LocatorTable) (c : Cell) : Cell :=
  if c.point ∈ I.visible then { c with addr := old.locate c.point } else c

variable {I J : Inputs} {old : LocatorTable} {d : Directory} {vs cells : List Cell}
    {h : Rows 10}

theorem reuse_spec (surv : Surviving I J old cells) (sub : vs ⊆ cells)
    (based : Based d cells) (order : vs.map Cell.point = J.visible) :
    let us := vs.map (reuse I old)
    us ⊆ cells ∧ us.map Cell.point = J.visible ∧
      (∀ p ∈ I.visible, p ∈ J.visible → (table us).locate p = old.locate p) ∧
      (∀ c ∈ vs, c.point ∉ I.visible → c.addr = (table us).locate c.point) := by
  intro us
  have eq : us.map Cell.point = J.visible := by
    unfold us
    rw [← order,List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply,reuse]
    split <;> rfl
  have names (c) (m : c ∈ vs) := table_named eq (reuse I old c) (List.mem_map_of_mem m)
  refine ⟨?_,eq,?_,?_⟩
  · intro c m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    unfold reuse
    split
    next hit =>
      obtain ⟨x,mx,pt,addr⟩ := surv _ hit (order ▸ List.mem_map_of_mem mv)
      have e : ({v with addr := old.locate v.point} : Cell) = x := by
        rw [← addr,show v.base = x.base by rw [based v (sub mv),based x mx,pt],← pt]
      exact e.symm ▸ mx
    exact sub mv
  · intro p m n
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (order ▸ n)
    simpa [reuse,m] using (names _ mc).symm
  intro c m n
  simpa [reuse,n] using names c m

theorem read_base {f : Fin 10} (src : Copy.Source h (.report f) vs) (c : Cell) (m : c ∈ vs) :
    ∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.base := by
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨⟨r,lk,z,_⟩,_,tl⟩ := src
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,lk,z⟩
    exact ih tl m

theorem reverse_source (src : Copy.Source h (.report 5) vs) (back : Back h 4 .nil vs) :
    Copy.Source h (.report 4) vs.reverse := by
  suffices ∀ acc, Copy.Source h (.report 4) acc → Back h 4 (head acc) vs →
      Copy.Source h (.report 4) (vs.reverse ++ acc) by simpa using this [] trivial back
  clear back
  induction vs with
  | nil => exact fun _ a _ => a
  | cons x xs ih =>
    intro acc a b
    obtain ⟨⟨r,lk,z,_⟩,_,tl⟩ := src
    obtain ⟨⟨v,l,n⟩,prev⟩ := b
    obtain rfl := Option.some.inj (lk.symm.trans l)
    rw [List.reverse_cons,List.append_assoc]
    exact ih tl (x::acc) ⟨⟨_,lk,z,n⟩,trivial,a⟩ prev

end DCH.Unified.Merger.SmallSideMerger

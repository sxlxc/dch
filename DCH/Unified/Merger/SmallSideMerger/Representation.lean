module

public import DCH.Unified.Merger.SmallSideMerger.Shape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


open ScanSafety

def bit (side : Bool) : Word := .scalar (if side then 1 else 0)

/-- Source, singleton and hull heads, orientation, partner maximum, bracketing
locators, shared partner locator and a scalar mode tag in field nine. -/
def header (side : Bool) (xs ys vs : List Cell) : Row :=
  let pair := fingers ys xs
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
      0 (head xs)) 1 (head ys)) 2 (head vs)) 3 (bit side)) 4 (lastPtr xs))
        5 pair.left) 6 pair.right) 7 pair.twin) 9 (.scalar 1)

structure SmallRep (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (owned : Rows 10) : Prop where
  legal : I.Legal
  data : ∃ side xs ys vs h, Oriented I side xs ys ∧ Graph d I xs ys vs h ∧
    Back h 3 .nil xs ∧ Back h 4 .nil vs ∧ dir ∉ h ∧
    owned = h.insert dir (header side xs ys vs) ∧
    (∃ us, us ⊆ xs ++ ys ∧ us.map Cell.point = I.visible ∧ loc = table us)
  bases : (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)

variable {d d' : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}

theorem header_safe {side : Bool} {xs ys vs : List Cell} {h : Rows 10}
    (b : Graph d I xs ys vs h) (f : Fin 10) : Ref h.keys (header side xs ys vs f) := by
  obtain ⟨l,r,t⟩ := fingers_safe ys b.first
  have last : Ref h.keys (lastPtr xs) := by
    intro i ptr
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp (head_mem ptr)
    exact source_live b.first (List.mem_reverse.mp m)
  fin_cases f <;> simp +decide [header,bit] <;>
    first | exact head_ref b.first | exact head_ref b.second | exact head_ref b.hull |
      assumption | simp [Ref]

namespace SmallRep
variable (rep : SmallRep d dir I loc owned)
include rep

theorem small : SmallSide I := by
  obtain ⟨_,_,_,_,_,o,_⟩ := rep.data
  exact o.small

theorem mode : ∃ row, owned.lookup dir = some row ∧ row 9 = .scalar 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := rep.data
  exact ⟨_,Finmap.lookup_insert _,by simp [header]⟩

theorem valid_loc : loc.Valid I := by
  obtain ⟨_,_,_,_,_,_,b,_,_,_,_,_,sub,order,rfl⟩ := rep.data
  exact table_valid order sub b.unique

theorem exact_space : owned.keys.card = 2*(I.left.length + I.right.length)+1 := by
  obtain ⟨_,_,_,_,_,_,b,_,_,free,rfl,_⟩ := rep.data
  rw [keys_insert_card_of_notMem _ (fun m => free (Finmap.mem_keys.mp m)),b.size]

theorem live_space : owned.keys.card ≤ C_sm * (1 + I.left.length + I.right.length) := by
  rw [rep.exact_space,C_sm];omega

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) :=
  rep.bases

theorem locator_base : ∀ p ∈ I.visible, ∃ row, owned.lookup (loc.locate p) = some row ∧
    row 0 = .ptr (d.base p) := by
  obtain ⟨_,xs,ys,_,h,_,b,_,_,free,rfl,vs,sub,order,rfl⟩ := rep.data
  have read (cs : List Cell) (src : Copy.Source h (.report 1) cs) : ∀ c ∈ cs, ∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.base := by
    clear * - src
    induction cs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨⟨r,lk,z,_⟩,_,tl⟩ := src
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,lk,z⟩
      exact ih tl c m
  intro p m
  rw [← order,List.mem_map] at m
  obtain ⟨c,mc,rfl⟩ := m
  obtain ⟨r,lk,z⟩ := (List.mem_append.mp (sub mc)).elim (read xs b.first c) (read ys b.second c)
  have ne : c.addr ≠ dir := fun e => free (e ▸ Finmap.mem_iff.mpr ⟨_,lk⟩)
  rw [← table_named order c mc,Finmap.lookup_insert_of_ne _ ne,← b.based c (sub mc)]
  exact ⟨r,lk,z⟩

theorem closed_ptrs : Safe d I owned := by
  obtain ⟨_,_,_,_,_,_,b,_,_,_,rfl,_⟩ := rep.data
  intro i v lk f j ptr
  rw [keys_insert_eq]
  by_cases e : i = dir
  · subst i
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    exact .inl (Finset.mem_insert_of_mem (header_safe b f _ ptr))
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact (b.safe _ _ lk f _ ptr).imp_left Finset.mem_insert_of_mem

theorem rep_congr_dir (same : ∀ p ∈ I.points, d'.base p = d.base p) :
    SmallRep d' dir I loc owned := by
  obtain ⟨side,xs,ys,vs,h,o,b,rest⟩ := rep.data
  refine ⟨rep.legal,⟨side,xs,ys,vs,h,o,?_,rest⟩,
    fun p m => by rw [same _ m];exact rep.bases.1 p m,
    fun x hx y hy e => rep.bases.2 hx hy ((same _ hx).symm.trans (e.trans (same _ hy)))⟩
  refine ⟨⟨b.first,b.second,b.hull,b.order,b.subset,?_,b.unique,b.cover,b.size,?_⟩,
    b.prev,b.prevHull,b.spare,b.five,b.six⟩
  · exact fun c m => (b.based _ m).trans (same _ (o.mem c m)).symm
  intro i r lk f j ptr
  exact (b.safe _ _ lk f _ ptr).imp_right fun ⟨p,m,e⟩ => ⟨p,m,e.trans (same p m).symm⟩

end SmallRep

end DCH.Unified.Merger.SmallSideMerger

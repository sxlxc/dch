module

public import DCH.Unified.Merger.PosState.Install
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open SiteWorklistFast (FastSite)
open Trees (Pin)
open Shelves (Shelf add)

def C_pos := C_inner + 512
theorem hC_pos : 0 < C_pos := by unfold C_pos;omega

def outer (i : ℕ) (l r : Shelf) : Row :=
  Function.update (directoryRow (.ptr i) (.ptr l.site) (.ptr r.site)) 9 (.scalar 0)

def deck (h : Rows 10) (x y : FastSite) (l r : Shelf) := add (add h false x l) true y r

structure Assembly (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable) (phi : ℕ)
    (owned : Rows 10) (i : ℕ) (h : Rows 10) (x y : FastSite) (l r : Shelf) : Prop where
  inside : Inner d i I loc phi h
  balance : ∃ k, phi = posPhi (potential I (selectedOrigins I) k) x y + C_conv * volume I
  left : Pin h i false I.left.length x
  right : Pin h i true I.right.length y
  low : Shelves.Fresh h l
  high : Shelves.Fresh (add h false x l) r
  fresh : dir ∉ deck h x y l r
  eq : owned = (deck h x y l r).insert dir (outer i l r)

structure PosRep (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) : Prop where
  parts : ∃ i h x y l r, Assembly d dir I loc phi owned i h x y l r
  away : ∀ p ∈ I.points, d.base p ∉ owned.keys

variable {d d' : Directory} {dir i phi : ℕ} {I : Inputs} {loc : LocatorTable}
  {owned h : Rows 10} {x y : FastSite} {l r : Shelf}

namespace Assembly
variable (a : Assembly d dir I loc phi owned i h x y l r)
include a

theorem toDeck : Seed.Contains h (deck h x y l r) := fun _ _ lk => a.high.sub _ _ (a.low.sub _ _ lk)

theorem sub : Seed.Contains h owned := by
  intro j v lk
  have rd := a.toDeck _ _ lk
  have ne : j ≠ dir := fun eq => a.fresh (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  rw [a.eq,Finmap.lookup_insert_of_ne _ ne,rd]

theorem size : owned.keys.card = h.keys.card + 9 := by
  rw [a.eq,keys_insert_card_of_notMem _ (fun m => a.fresh (Finmap.mem_keys.mp m)),
    deck,a.high.card,a.low.card]

end Assembly

namespace PosRep
variable (z : PosRep d dir I loc phi owned)
include z

omit z in
theorem ofRepaired (a : Assembly d dir I loc phi owned i h x y l r)
    (free : ∀ p ∈ I.points, d.base p ∉ owned.keys) : PosRep d dir I loc phi owned :=
  ⟨⟨i,h,x,y,l,r,a⟩,free⟩

theorem inner : ∃ i h, Inner d i I loc phi h ∧ Seed.Contains h owned := by
  obtain ⟨i,h,_,_,_,_,a⟩ := z.parts
  exact ⟨i,h,a.inside,a.sub⟩

theorem mode : ∃ row, owned.lookup dir = some row ∧ row 9 = .scalar 0 := by
  obtain ⟨_,_,_,_,_,_,a⟩ := z.parts
  rw [a.eq];exact ⟨_,Finmap.lookup_insert _,rfl⟩

theorem pos_width : PosWidth I := by obtain ⟨_,_,a,_⟩ := z.inner;exact a.pos_width
theorem not_small : ¬ SmallSideMerger.SmallSide I := (width_iff I).mp z.pos_width
theorem legal : I.Legal := by obtain ⟨_,_,a,_⟩ := z.inner;exact a.legal
theorem valid_loc : loc.Valid I := by obtain ⟨_,_,a,_⟩ := z.inner;exact a.valid_loc
theorem reserve : C_conv * volume I ≤ phi := by obtain ⟨_,_,a,_⟩ := z.inner;exact a.reserve

omit z in
private theorem space (c m n : ℕ) (le : m ≤ c*n) (pos : 1 ≤ n) : m+9 ≤ (c+512)*n := by
  rw [Nat.add_mul];omega

theorem live_space : owned.keys.card ≤ C_pos * (1 + I.left.length + I.right.length) := by
  obtain ⟨_,_,_,_,_,_,a⟩ := z.parts
  rw [a.size]
  exact space C_inner _ _ a.inside.live_space (by omega)

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,a,_⟩ := z.inner
  exact ⟨z.away,a.base_disjoint.2⟩

theorem locator_base : ∀ p ∈ I.visible, ∃ row, owned.lookup (loc.locate p) = some row ∧
    row 0 = .ptr (d.base p) := by
  obtain ⟨_,_,a,sub⟩ := z.inner
  intro p m
  obtain ⟨r,lk,b⟩ := a.locator_base p m
  exact ⟨r,sub _ _ lk,b⟩

theorem rep_congr_dir (same : ∀ p ∈ I.points, d'.base p = d.base p) :
    PosRep d' dir I loc phi owned := by
  obtain ⟨i,h,x,y,l,r,a⟩ := z.parts
  exact ⟨⟨i,h,x,y,l,r,{a with inside := a.inside.rep_congr_dir same}⟩,
    fun p m => by rw [same _ m];exact z.away p m⟩

end PosRep

end DCH.Unified.Merger.PosState

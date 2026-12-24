module

public import DCH.Unified.Merger.PosState.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Inner

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned : Rows 10} (a : Inner d dir I loc phi owned)
include a

theorem legal : I.Legal := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  exact b.view.direct.legal

theorem valid_loc : loc.Valid I := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  exact b.view.direct.valid_loc

omit a in
private theorem space (i c f v n k : ℕ) (hn : 0 < n) (h : k ≤ c*n) :
    k+1 ≤ (i+c+f+v+256)*n := by simp only [Nat.add_mul];omega

theorem live_space : owned.keys.card ≤ C_inner * (1 + I.left.length + I.right.length) := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  rw [b.card]
  exact space MergerInit.C_init C fastRate C_conv _ _ (by omega) b.view.direct.live_space

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  exact ⟨a.away,b.view.direct.base_disjoint.2⟩

theorem locator_base : ∀ p ∈ I.visible, ∃ row, owned.lookup (loc.locate p) = some row ∧
    row 0 = .ptr (d.base p) := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  intro p m
  obtain ⟨r,l,k⟩ := b.view.direct.locator_base p m
  obtain ⟨x,n,_,e⟩ := b.view.named p m
  have read := b.view.unchanged b.reverse x n
  rw [e,l] at read
  have ne : loc.locate p ≠ dir := fun eq => b.fresh (eq ▸ Finmap.mem_of_lookup_eq_some read)
  exact ⟨r,by rw [b.eq,Finmap.lookup_insert_of_ne _ ne,read],k⟩

theorem mode : ∃ row, owned.lookup dir = some row ∧ row 9 = .scalar 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  rw [b.eq]
  exact ⟨_,Finmap.lookup_insert _,by simp [headerRow]⟩

theorem not_small : ¬ SmallSideMerger.SmallSide I := (width_iff I).mp a.pos_width

theorem closed_ptrs : ∀ i row, owned.lookup i = some row →
    ∀ f : Fin 10, ∀ addr, row f = .ptr addr →
      addr ∈ owned.keys ∨ ∃ p ∈ I.points, addr = d.base p := by
  obtain ⟨root,_,h,g,xs,ys,_,_,b⟩ := a.parts
  rw [b.eq,keys_insert_eq]
  intro i row lk f j ptr
  by_cases e : i = dir
  · subst i
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    left
    apply Finset.mem_insert_of_mem
    rw [b.reverse.keys,Finmap.mem_keys]
    have hit (zs : List Site) (sub : zs ⊆ xs ++ ys) (eq : front zs = .ptr j) : j ∈ h := by
      cases zs with
      | nil => contradiction
      | cons z zs => exact Word.ptr.inj eq ▸ b.view.live z (sub List.mem_cons_self)
    fin_cases f <;> simp +decide [headerRow,directoryRow] at ptr
    · obtain ⟨_,_,⟨_,_,_,_,_,l,_⟩,_⟩ := b.view.roots.access
      exact ptr ▸ Finmap.mem_of_lookup_eq_some l
    · exact hit xs (fun _ m => List.mem_append_left _ m) ptr
    exact hit ys (fun _ m => List.mem_append_right _ m) ptr
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact (b.view.sealed b.reverse _ _ lk _ _ ptr).imp_left Finset.mem_insert_of_mem

theorem rep_congr_dir (same : ∀ p ∈ I.points, d'.base p = d.base p) :
    Inner d' dir I loc phi owned := by
  obtain ⟨i,k,h,g,xs,ys,x,y,b⟩ := a.parts
  exact ⟨a.pos_width,⟨i,k,h,g,xs,ys,x,y,{b with view := b.view.congr_dir same}⟩,
    fun p m => by rw [same _ m];exact a.away p m⟩

theorem reserve : C_conv * volume I ≤ phi := by
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := a.parts
  rw [b.deposit]; exact Nat.le_add_left ..

end Inner

end DCH.Unified.Merger.PosState

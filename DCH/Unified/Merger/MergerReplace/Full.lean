module

public import DCH.Unified.Merger.MergerReplace.Incoming
public import DCH.Unified.Merger.MergerReplace.SearchRows
public import DCH.Unified.Merger.MergerReplace.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

open PerturbBridge

def C := treeCap + 1024

def header (root : ℕ) (xs ys : List ℕ) :=
  CertRefine.directoryRow (.ptr root) (Search.front xs) (Search.front ys)

/-- The two bypass chains use distinct physical rows even if their
input point coordinates coincide. Field zero reaches the splitter list. -/
structure MergerRep (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) : Prop where
  parts : ∃ root x l r xs ys, IndexRep d root I loc phi x ∧
    Search.Chain l (west I) xs ∧ Search.Chain r (east I) ys ∧
    r.Disjoint (l ∪ x) ∧ l.Disjoint x ∧ dir ∉ r ∪ (l ∪ x) ∧
    owned = (r ∪ (l ∪ x)).insert dir (header root xs ys)
  away : ∀ q ∈ I.points, d.base q ∉ owned.keys
  wired : Wire.Wired owned dir I loc

variable {d d' : Directory} {dir root phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {h x l r : Rows 10} {xs ys : List ℕ}

theorem Search.Chain.card {vs : List TaggedPoint} (a : Search.Chain l vs xs) :
    l.keys.card = vs.length := by rw [a.keys,List.toFinset_card_of_nodup a.nd,a.len]

theorem IndexRep.root_mem (a : IndexRep d root I loc phi x) : root ∈ x.keys := by
  obtain ⟨_,_,_,_,_,_,f,_⟩ := a.parts
  exact f.front rfl

theorem extend_sealed (a : Sealed d I x) (b : Pointers l l.keys) : Sealed d I (l ∪ x) := by
  intro i row lk f j ptr
  rw [Finmap.keys_union,Finset.mem_union]
  by_cases m : i ∈ l
  · rw [Finmap.lookup_union_left m] at lk
    exact .inl (.inl (b _ _ lk _ _ ptr))
  rw [Finmap.lookup_union_right m] at lk
  exact (a _ _ lk _ _ ptr).imp_left Or.inr

namespace MergerRep
variable (a : MergerRep d dir I loc phi h)
include a

theorem legal : I.Legal := by
  obtain ⟨_,_,_,_,_,_,b,_⟩ := a.parts
  exact b.legal

theorem valid_loc : loc.Valid I := by
  obtain ⟨_,_,_,_,_,_,b,_⟩ := a.parts
  exact b.valid_loc

theorem live_space : h.keys.card ≤ C * (1+I.left.length+I.right.length) := by
  obtain ⟨_,_,_,_,_,_,b,u,v,dr,dl,n,rfl⟩ := a.parts
  rw [keys_insert_card_of_notMem _ (fun m => n (Finmap.mem_keys.mp m)),rows_union_card dr,
    rows_union_card dl,u.card,v.card]
  have bound := b.live_space
  change _ ≤ (treeCap+1024)*_
  rw [Nat.add_mul]
  simp only [west,east,wrap,List.length_cons,List.length_append,List.length_nil,List.length_map]
  omega

theorem base_disjoint :
    (∀ q ∈ I.points, d.base q ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,_,_,_,b,_⟩ := a.parts
  exact ⟨a.away,b.base_disjoint.2⟩

theorem locator_base : ∀ q ∈ I.visible, ∃ r, h.lookup (loc.locate q) = some r ∧
    r 0 = .ptr (d.base q) := by
  obtain ⟨_,_,_,_,_,_,b,_,_,dr,dl,n,rfl⟩ := a.parts
  intro q m
  obtain ⟨v,lk,z⟩ := b.locator_base q m
  have l := under dr (under dl lk)
  have ne : loc.locate q ≠ dir := fun e => n (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩)
  exact ⟨v,(Finmap.lookup_insert_of_ne _ ne).trans l,z⟩

theorem closed_ptrs : ∀ i row, h.lookup i = some row → ∀ f : Fin 10, ∀ j, row f = .ptr j →
    j ∈ h.keys ∨ ∃ q ∈ I.points, j = d.base q := by
  obtain ⟨root,x,l,r,xs,ys,b,u,v,_,_,_,rfl⟩ := a.parts
  intro i row lk f j ptr
  rw [keys_insert_eq,Finset.mem_insert]
  by_cases e : i = dir
  · subst i
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    left;right
    simp only [Finmap.keys_union,Finset.mem_union]
    fin_cases f <;> simp +decide [header,CertRefine.directoryRow] at ptr
    · subst j;exact .inr (.inr b.root_mem)
    · exact .inr (.inl (MergerBands.Patch.front u.path.spine ptr))
    exact .inl (MergerBands.Patch.front v.path.spine ptr)
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact (extend_sealed (extend_sealed b.closed_ptrs u.safe) v.safe _ _ lk f j ptr).imp_left Or.inr

theorem rep_congr_dir (same : ∀ q ∈ I.points, d'.base q = d.base q) :
    MergerRep d' dir I loc phi h := by
  obtain ⟨i,b,l,r,xs,ys,rep,rest⟩ := a.parts
  exact ⟨⟨i,b,l,r,xs,ys,rep.rep_congr_dir same,rest⟩,
    fun z m => by rw [same z m];exact a.away z m,a.wired⟩

end MergerRep

end DCH.Unified.Merger.MergerReplace

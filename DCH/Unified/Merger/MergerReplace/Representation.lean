module

public import DCH.Unified.Merger.MergerReplace.Selections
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

open MergerBands

def Sealed (d : Directory) (I : Inputs) (h : Rows 10) :=
  ∀ i r, h.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
    j ∈ h.keys ∨ ∃ p ∈ I.points, j = d.base p

/-- Link the physical guard and shortcut heads to the same gap records
whose directional sweep certifies the geometric family. -/
def Family (h : Rows 10) (v b g k : Word) (V : List TaggedPoint)
    (bs : List Gaps.Band) :=
  let result := (Init.batch V bs).result
  Renew.Cursor h v V ∧ Gaps.Records h b bs ∧
  ∃ gs ks, SymbolicCreate.SymGuardList h g result.1 gs ∧
    SymbolicCreate.SymShortcutList h k result.2 ks

def Families (I : Inputs) (band : ℕ) (h : Rows 10) :=
  ∃ row bs cs, h.lookup band = some row ∧
    Family h (row 1) (row 3) (row 4) (row 5) (PerturbBridge.east I) bs ∧
    Family h (row 2) (row 6) (row 7) (row 8) (PerturbBridge.west I) cs ∧
    ∀ᶠ t in levels, Init.Realization I bs cs t

/-- Interface at the published band directory, before indexing. -/
structure CertifiedBands (d : Directory) (band : ℕ) (I : Inputs)
    (loc : LocatorTable) (base : Rows 10) : Prop where
  layout : Layout d band I loc base
  families : Families I band base
  safe : Sealed d I base
  size : base.keys.card ≤ 1024 * (1+I.left.length+I.right.length)

variable {d d' : Directory} {band dir p phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {h base : Rows 10} {zs : List Segment} {w : Word}

theorem CertifiedBands.core (a : CertifiedBands d band I loc base) :
    ∃ root owned r, base.lookup band = some r ∧ r 0 = .ptr root ∧
      CoreRep d root I loc owned ∧ Seed.Contains owned base := by
  obtain ⟨core,aux,root,r,rep,hd,fresh,_,sep,rfl⟩ := a.layout.parts
  refine ⟨root,core,r,under sep (Finmap.lookup_insert _),hd,rep,?_⟩
  intro i row lk
  exact under sep ((Finmap.lookup_insert_of_ne _ (fun (e : i = band) =>
    fresh (e ▸ Finmap.mem_iff.mpr ⟨_,lk⟩))).trans lk)

theorem CertifiedBands.congr_dir (a : CertifiedBands d band I loc base)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) : CertifiedBands d' band I loc base := by
  refine ⟨?_,a.families,?_,a.size⟩
  · obtain ⟨core,aux,root,r,rep,rest⟩ := a.layout.parts
    exact ⟨core,aux,root,r,rep.rep_congr_dir same,rest⟩
  intro i r lk f j ptr
  exact (a.safe _ _ lk f j ptr).imp_right fun ⟨x,m,e⟩ => ⟨x,m,e.trans (same x m).symm⟩

theorem Forest.sealed (a : Forest base band w zs p h) (hd : band ∈ base.keys)
    (safe : Sealed d I base) : Sealed d I h := by
  induction a with
  | nil => exact safe
  | @cons addr next z zs row p q tree rest one tail sep fresh ih =>
    have sub : base.keys ⊆ rest.keys := by
      intro i m
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      exact Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk)
    intro i r lk f j ptr
    rw [keys_insert_eq,Finmap.keys_union,Finset.mem_insert,Finset.mem_union]
    by_cases e : i = addr
    · subst i
      rw [Finmap.lookup_insert] at lk
      obtain rfl := Option.some.inj lk
      rcases one.links ptr with rfl | l | m
      · exact .inl (.inr (.inr (sub hd)))
      · exact .inl (.inr (.inr (tail.front l)))
      exact .inl (.inr (.inl m))
    rw [Finmap.lookup_insert_of_ne _ e] at lk
    by_cases m : i ∈ tree
    · rw [Finmap.lookup_union_left m] at lk
      exact .inl (.inr ((Finset.mem_union.mp (one.safe i r lk f j ptr)).imp_right (fun m => sub m)))
    rw [Finmap.lookup_union_right m] at lk
    exact (ih _ _ lk f j ptr).imp_left fun k => .inr (.inr k)

def factor : ℕ := 37
/-- Keep the large clocks of the compiled predicate routines opaque to
arithmetic normalization. Only their verified lower bounds are needed. -/
opaque allowance (n : ℕ) : { m : ℕ // n ≤ m } := ⟨n,le_rfl⟩

def unitPrice := (allowance (MergerBands.Update.rate factor + 120)).val

def potential (I : Inputs) (selected : Finset Point) (reserve : ℕ) :=
  (1+unitPrice)*credit I selected factor + (1+oracleCost)*reserve

def seedCost := (1+oracleCost) *
  (FingerTree24Mut.K_del * (Splitter.extendCost+64))

def extraCost := (allowance seedCost).val + (1+unitPrice)*41

def treeCap := (physSplitter.C+1)*16 + extraCost + 2048

private theorem capBound (x y : ℕ) : x + 1024 ≤ (x+1)*16+y+2048 ∧ 1024+(x+1)*16 ≤ (x+1)*16+y+2048 := by omega

theorem treeCap_min : physSplitter.C + 1024 ≤ treeCap := by
  exact (capBound physSplitter.C extraCost).1

/-- A nonempty chain of open or suspended physical splitters, rooted at
the public descriptor. Each source is covered in its own chain order. -/
structure IndexRep (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) : Prop where
  legal : I.Legal
  parts : ∃ band base zs p selected, CertifiedBands d band I loc base ∧
    Forest base band (.ptr dir) zs p owned ∧
    chain false zs = I.left ∧ chain true zs = I.right ∧
    mass zs ≤ 16*(1+I.left.length+I.right.length) ∧
    selected = selectedOrigins I ∧ phi = potential I selected p
  away : ∀ q ∈ I.points, d.base q ∉ owned.keys

namespace IndexRep
variable (a : IndexRep d dir I loc phi h)
include a

theorem valid_loc : loc.Valid I := by
  obtain ⟨_,_,_,_,_,b,_⟩ := a.parts
  obtain ⟨_,_,_,_,_,rep,_⟩ := b.core
  exact rep.valid_loc

theorem live_space : h.keys.card ≤ treeCap * (1+I.left.length+I.right.length) := by
  obtain ⟨_,_,_,_,_,b,f,_,_,bound,_⟩ := a.parts
  apply f.space.trans
  apply (Nat.add_le_add b.size (Nat.mul_le_mul_left _ bound)).trans
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (capBound physSplitter.C extraCost).2

theorem base_disjoint :
    (∀ q ∈ I.points, d.base q ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,_,_,b,_⟩ := a.parts
  obtain ⟨_,_,_,_,_,rep,_⟩ := b.core
  exact ⟨a.away,rep.bases.2⟩

theorem locator_base : ∀ q ∈ I.visible, ∃ r, h.lookup (loc.locate q) = some r ∧
    r 0 = .ptr (d.base q) := by
  obtain ⟨_,_,_,_,_,b,f,_⟩ := a.parts
  obtain ⟨_,_,_,_,_,rep,inc⟩ := b.core
  intro q m
  obtain ⟨r,l,e⟩ := rep.locator_base q m
  exact ⟨r,f.contains _ _ (inc _ _ l),e⟩

theorem closed_ptrs : ∀ i r, h.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
    j ∈ h.keys ∨ ∃ x ∈ I.points, j = d.base x := by
  obtain ⟨_,_,_,_,_,b,f,_⟩ := a.parts
  obtain ⟨_,_,_,lk,_⟩ := b.core
  exact f.sealed (Finmap.mem_of_lookup_eq_some lk) b.safe

theorem rep_congr_dir (same : ∀ q ∈ I.points, d'.base q = d.base q) :
    IndexRep d' dir I loc phi h := by
  obtain ⟨i,b,s,q,sel,x,rest⟩ := a.parts
  exact ⟨a.legal,⟨i,b,s,q,sel,x.congr_dir same,rest⟩,
    fun z m => by rw [same z m];exact a.away z m⟩

end IndexRep

end DCH.Unified.Merger.MergerReplace

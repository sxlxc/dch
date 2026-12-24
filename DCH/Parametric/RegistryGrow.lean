module

public import DCH.Parametric.RegistryAllocate
import Mathlib.Tactic

/-! Extend all four address maps of the registry with the allocator's
returned descriptor and link cells. Existing logical IDs retain their
physical addresses under the extension. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence
open scoped Classical

abbrev Kind := Option Lane
def loc (c : Directory) (k : Kind) : Ref→ℕ := k.elim c.nodes.address c.link
def Distinct (live : Finset Ref) (f : Kind→Ref→ℕ) :=
  ∀ j k r u,r∈live → u∈live → f j r=f k u → j=k ∧ r=u

theorem Directory.unique (c : Directory) : Distinct c.nodes.live (loc c) := by
  intro j k r u hr hu eq
  cases j with
  | none =>
    cases k with
    | none => exact ⟨rfl,c.nodes.distinct hr hu eq⟩
    | some k => exact (Finset.disjoint_left.mp (c.separate k) (Finset.mem_image_of_mem _ hr) (Finset.mem_image.mpr ⟨u,hu,eq.symm⟩)).elim
  | some j =>
    cases k with
    | none => exact (Finset.disjoint_left.mp (c.separate j) (Finset.mem_image_of_mem _ hu) (Finset.mem_image.mpr ⟨r,hr,eq⟩)).elim
    | some k =>
      by_cases same : j=k
      · subst k;exact ⟨rfl,c.uniform j hr hu eq⟩
      · exact (Finset.disjoint_left.mp (c.split j k same) (Finset.mem_image_of_mem _ hr) (Finset.mem_image.mpr ⟨u,hu,eq.symm⟩)).elim

def directory (live : Finset Ref) (f : Kind→Ref→ℕ) (sep : Distinct live f) : Directory where
  nodes := ⟨live,f none,fun _ hr _ hu eq => (sep _ _ _ _ hr hu eq).2⟩
  link k := f (some k)
  uniform k := fun _ hr _ hu eq => (sep (some k) _ _ _ hr hu eq).2
  split j k ne := by
    apply Finset.disjoint_left.mpr
    intro a first second
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp first
    obtain ⟨u,hu,eq'⟩ := Finset.mem_image.mp second
    exact ne (Option.some.inj (sep (some j) (some k) _ _ hr hu (eq.trans eq'.symm)).1)
  separate k := by
    apply Finset.disjoint_left.mpr
    intro a first second
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp first
    obtain ⟨u,hu,eq'⟩ := Finset.mem_image.mp second
    cases (sep none (some k) _ _ hr hu (eq.trans eq'.symm)).1

def extended (c : Directory) (r : Ref) (new_ : Kind→ℕ) (k : Kind) := Function.update (loc c k) r (new_ k)

def extendedDirectory (c : Directory) (r : Ref) (n : Kind→ℕ) (fresh : ∀j k u,u∈c.nodes.live → n j≠loc c k u)
    (different : Function.Injective n) : Directory :=
  directory (insert r c.nodes.live) (extended c r n) (by
    intro j k x y hx hy eq
    by_cases hit : x=r
    · subst x
      by_cases e : y=r
      · subst y;exact ⟨different (by simpa [extended] using eq),rfl⟩
      · exact (fresh j k y ((Finset.mem_insert.mp hy).resolve_left e) (by simpa [extended,e] using eq)).elim
    · have old := (Finset.mem_insert.mp hx).resolve_left hit
      by_cases e : y=r
      · subst y;exact (fresh k j x old (by simpa [extended,hit] using eq.symm)).elim
      · exact c.unique j k x y old ((Finset.mem_insert.mp hy).resolve_left e) (by simpa [extended,hit,e] using eq))

theorem At.loc_live {c e h state} (ok : At c e h state) (k : Kind) {r} (hr : r∈c.nodes.live) : loc c k r∈h.keys := by
  cases k with
  | none => obtain ⟨row,rd,_⟩ := ok.descriptors r hr;exact Finmap.mem_of_lookup_eq_some rd
  | some k => exact Finmap.mem_of_lookup_eq_some (ok.lanes k r hr)

def index (d : ℕ) (f : Lane→ℕ) (k : Kind) := k.elim d f

theorem active (d : ℕ) (f : Lane→ℕ) (k : Kind) : index d f k∈addresses d (lanes f) := by
  cases k with | none => exact List.mem_cons_self | some k => cases k <;> simp [addresses,lanes,index]

theorem Built.injective {base h origin x y tag d f} (ok : Built base h origin x y tag d (lanes f)) : Function.Injective (index d f) := by
  have nd := ok.distinct
  simp [lanes,addresses,List.nodup_cons] at nd
  intro i j same
  cases i with
  | none => cases j with | none => rfl | some j => cases j <;> simp_all [index,eq_comm]
  | some i =>
    cases j with
    | none => cases i <;> simp_all [index,eq_comm]
    | some j => cases i <;> cases j <;> simp_all [index,eq_comm]

theorem Built.fresh_for {base h origin x y tag d f c e state} (ok : Built base h origin x y tag d (lanes f))
    (old : At c e base state) (j k : Kind) (u : Ref) (hu : u∈c.nodes.live) : index d f j≠loc c k u :=
  fun eq => ok.unused _ (active d f j) (eq ▸ old.loc_live k hu)

end DCH.IntervalTree.Registry.Native

module

public import DCH.Incremental.InsertionBounds
public import DCH.JoinDelete
import Mathlib.Tactic

/-! Relinking the two endpoints of a deleted interval in an ordered vertex
chain. Negating the order coordinate proves the successor case from the
predecessor case. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger

def Linked (f : Point → ℝ) (A : Set Point) (a : Point) (neighbor : Option Point) : Prop :=
  (∀ b ∈ neighbor, b ∈ A ∧ f b < f a) ∧
  ∀ b ∈ A, f b < f a → ∃ v ∈ neighbor, f b ≤ f v

def negX (a : Point) := -a.1

theorem valid_links {N : Neighbors} {S : Finset Point} : N.Valid S ↔
    N.point ∈ upperVertices S ∧ Linked Prod.fst (upperVertices S) N.point N.prev ∧
      Linked negX (upperVertices S) N.point N.next := by
  obtain ⟨l,v,r⟩ := N
  constructor
  · rintro ⟨vertex,prev,next⟩
    refine ⟨vertex,?_,?_⟩
    · cases l <;> simp_all [Linked,Adjacent,Option.mem_def] <;> grind
    · cases r <;> simp_all [Linked,Adjacent,Option.mem_def,negX] <;> grind
  · rintro ⟨vertex,prev,next⟩
    refine ⟨vertex,?_,?_⟩
    · cases l <;> simp_all [Linked,Adjacent,Option.mem_def] <;> grind
    · cases r <;> simp_all [Linked,Adjacent,Option.mem_def,negX] <;> grind

structure Cut (f : Point → ℝ) (A B : Set Point) (p : Point) (l r : Option Point) : Prop where
  pivot : p ∈ B
  left : ∀ b ∈ l, b ∈ A ∧ f b < f p
  right : ∀ b ∈ r, b ∈ A ∧ f p < f b
  region : ∀ q, q ∈ B ↔ q = p ∨ q ∈ A ∧
    ((∃ z ∈ l, f q ≤ f z) ∨ ∃ z ∈ r, f z ≤ f q)

theorem Cut.reverse {A B p l r} (h : Cut Prod.fst A B p l r) :
    Cut negX A B p r l := by
  refine ⟨h.pivot,fun z hz => ⟨(h.right _ hz).1,neg_lt_neg (h.right _ hz).2⟩,
    fun z hz => ⟨(h.left _ hz).1,neg_lt_neg (h.left _ hz).2⟩,?_⟩
  intro q
  rw [h.region]; simp only [negX,neg_le_neg_iff]; exact or_congr Iff.rfl (and_congr Iff.rfl or_comm)

theorem Cut.pivot_link {f A B p l r} (h : Cut f A B p l r) : Linked f B p l := by
  obtain ⟨hp,hl,hr,hb⟩ := h
  refine ⟨fun q hq => ⟨(hb _).mpr (.inr ⟨(hl _ hq).1,.inl ⟨q,hq,le_rfl⟩⟩),(hl _ hq).2⟩,?_⟩
  intro q hq before
  rcases (hb q).mp hq with rfl | ⟨_,keep | ⟨z,hz,le⟩⟩
  · exact (lt_irrefl _ before).elim
  · exact keep
  · exact (before.asymm ((hr z hz).2.trans_le le)).elim

/-- In the successor of the pivot the predecessor becomes the pivot. At
all other surviving old records the predecessor field remains valid. -/
theorem Cut.old_link {f A B p l r} (h : Cut f A B p l r) (inj : Set.InjOn f A)
    {a : Point} {old : Option Point} (valid : Linked f A a old)
    (ha : a ∈ A) (hb : a ∈ B) (ne : a ≠ p) :
    Linked f B a (if a ∈ r then some p else old) := by
  obtain ⟨hp,hl,hr,region⟩ := h
  have pick {u v : Point} {o : Option Point} (hu : u ∈ o) (hv : v ∈ o) : u=v :=
    Option.some.inj ((Option.mem_def.mp hu).symm.trans (Option.mem_def.mp hv))
  obtain ⟨mem,best⟩ := valid
  split
  next atRight =>
    have hpLt := (hr a atRight).2
    refine ⟨by simpa [Option.mem_def] using And.intro hp hpLt,?_⟩
    intro b bmem ba
    refine ⟨p,rfl,?_⟩
    rcases (region b).mp bmem with rfl | ⟨_,⟨z,hz,le⟩ | ⟨z,hz,le⟩⟩
    · rfl
    · exact le.trans (hl _ hz).2.le
    · exact ((pick hz atRight ▸ le).not_gt ba).elim
  next away =>
    rcases ((region a).mp hb).resolve_left ne with ⟨_,⟨z,hz,az⟩ | ⟨z,hz,za⟩⟩
    · have ap := az.trans_lt (hl _ hz).2
      refine ⟨?_,?_⟩
      · intro b bm
        obtain ⟨inA,ba⟩ := mem _ bm
        exact ⟨(region b).mpr (.inr ⟨inA,.inl ⟨z,hz,ba.le.trans az⟩⟩),ba⟩
      · intro b inB ba
        rcases (region b).mp inB with rfl | other
        · exact (ap.asymm ba).elim
        · exact best b other.1 ba
    · have zmem := hr _ hz
      have lt : f z < f a := lt_of_le_of_ne za fun eq => away (inj zmem.1 ha eq ▸ hz)
      obtain ⟨b,bm,zb⟩ := best z zmem.1 lt
      refine ⟨?_,?_⟩
      · intro u hu
        rw [pick hu bm]
        exact ⟨(region _).mpr (.inr ⟨(mem b bm).1,.inr ⟨z,hz,zb⟩⟩),(mem b bm).2⟩
      · intro u hu ua
        rcases (region u).mp hu with rfl | he
        · exact ⟨b,bm,zmem.2.le.trans zb⟩
        · exact best u he.1 ua

end DCH.Incremental

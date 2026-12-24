module

public import DCH.Merger.TieGuardForm
import Mathlib.Tactic

/-! A finite row layout. Two scalar fields hold an original coordinate and one indicator per possible tag records the interpretation. Auxiliary endpoints have no numeric payload. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


instance : Fintype Layer where
  elems := {.inner,.gate,.outer,.hidden}
  complete := by intro a;cases a <;> simp

instance : Fintype Boundary where
  elems := Finset.univ.image (fun p : Layer × Bool => Boundary.mk p.1 p.2)
  complete c := Finset.mem_image.mpr ⟨(c.layer,c.east),Finset.mem_univ _,rfl⟩

inductive Kind
  | raw
  | source (l : Level)
  | border (c : Boundary) (l : Level)
  | guard (c : Boundary)
  deriving DecidableEq

instance : Fintype Kind where
  elems := insert .raw ((Finset.univ.image Kind.source ∪
      Finset.univ.image (fun p : Boundary × Level => Kind.border p.1 p.2)) ∪ Finset.univ.image Kind.guard)
  complete c := by
    cases c with
    | raw => exact Finset.mem_insert_self ..
    | source l => exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    | border b l => exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b,l),Finset.mem_univ _,rfl⟩)))
    | guard b => exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ b)))

abbrev Field := Bool ⊕ Kind
abbrev width := Fintype.card Field
abbrev column := Fintype.equivFin Field

structure Payload where
  pt : Point
  kind : Kind

namespace Payload

def get (r : Payload) : Field → ℝ
  | .inl false => r.pt.1
  | .inl true => r.pt.2
  | .inr k => if r.kind=k then 1 else 0

def word (r : Payload) (f : Fin width) := r.get (column.symm f)

theorem read (r : Payload) (f : Field) : r.word (column f)=r.get f := by
  simp [word]

def raw (p : Point) : Payload := ⟨p,.raw⟩
def source (a : Mark) : Payload := ⟨a.pt,.source a.level⟩
def border (c : Boundary) (l : Level) : Payload := ⟨(0,0),.border c l⟩
def guard (c : Boundary) : Payload := ⟨(0,0),.guard c⟩

end Payload

theorem scalar_sum {α X V U : Type} {a : X → α → ℝ} {f : U → (V → ℝ) → X → ℝ}
    (good : ∀i,Fixed.Form a (f i)) (D : Finset U) :
    Fixed.Form a (fun v x => ∑i∈D,f i v x) := by
  induction D using Finset.induction_on with
  | empty => simpa using (Fixed.Form.scalar (a:=a) (V:=V) 0)
  | @insert i D ne ih =>
    simp only [Finset.sum_insert ne]
    exact (good i).add ih

end DCH.Merger.Tie

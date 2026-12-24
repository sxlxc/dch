module

public import DCH.Merger.RimOuter
import Mathlib.Tactic

/-! A pair of extreme vertices. The two endpoints can be shared
across any family of subchains of the reference set. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

structure Ends where
  left : Point
  right : Point

namespace Ends
variable {e : Ends}

def add (e : Ends) (S : Finset Point) := insert e.right (insert e.left S)
def wrap (e : Ends) (ps : List Point) := e.left::ps++[e.right]

@[simp] theorem mem : z∈e.add S ↔ z=e.right ∨ z=e.left ∨ z∈S := by
  simp [add]

theorem ext (e : Ends) (S : Finset Point) : S⊆e.add S := fun _ m => mem.mpr (.inr (.inr m))

theorem mono (e : Ends) (sub : S⊆R) : e.add S⊆e.add R :=
  Finset.insert_subset_insert _ (Finset.insert_subset_insert _ sub)

@[simp] theorem wrapped (e : Ends) (ps : List Point) :
    (e.wrap ps).toFinset=e.add ps.toFinset := by
  ext z
  simp only [List.mem_toFinset,wrap,List.mem_append,List.mem_cons,mem]
  tauto

structure Around (e : Ends) (R : Finset Point) : Prop where
  width : e.left.1<e.right.1
  before : ∀p∈R,e.left.1<p.1
  after : ∀p∈R,p.1<e.right.1

structure Fresh (e : Ends) (R : Finset Point) : Prop where
  left : ∀z∈R,e.left.1≠z.1
  right : ∀z∈insert e.left R,e.right.1≠z.1

structure Fit (e : Ends) (R : Finset Point) : Prop where
  first : Low R e.left
  last : Low (insert e.left R) e.right

theorem Around.sub (a : e.Around R) (sub : S⊆R) : e.Around S :=
  ⟨a.width,fun _ m => a.before _ (sub m),fun _ m => a.after _ (sub m)⟩

theorem Around.next (a : e.Around R) : ∀p∈insert e.left R,p.1<e.right.1 := by
  intro p m
  rcases Finset.mem_insert.mp m with rfl|m
  · exact a.width
  · exact a.after _ m

theorem Around.fresh (a : e.Around R) : e.Fresh R :=
  ⟨fun _ m => (a.before _ m).ne,fun _ m => (a.next _ m).ne'⟩

theorem Fit.chain (ok : e.Fit R) (sub : S⊆R) (a : e.Around S) :
    UpperChain (e.add S)=e.wrap (UpperChain S) := by
  rw [add,ok.last.post (Finset.insert_subset_insert _ sub) a.next,ok.first.pre sub a.before]
  rfl

theorem Fit.position (ok : e.Fit R) (a : e.Fresh R) (sub : S⊆R) (gp : GeneralPosition S) :
    GeneralPosition (e.add S) :=
  ok.last.clean.position (Finset.insert_subset_insert _ sub)
    (ok.first.clean.position sub gp a.left) a.right

end Ends

end Rim

end DCH.Merger

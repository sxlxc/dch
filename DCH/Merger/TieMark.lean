module

public import DCH.Perturb.Online
public import DCH.Merger.Report
import Mathlib.Tactic

/-! A source occurrence has a priority as well as a coordinate. The left occurrence may be lowered once before a replacement on the right. Priorities break ties only between copies of exactly the same point. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


inductive Level where
  | high
  | right
  | low
  deriving DecidableEq

instance : Fintype Level where
  elems := {.high,.right,.low}
  complete := by intro a; cases a <;> simp

def Level.side : Level → Bool
  | .right => true
  | _ => false

def Level.score : Level → ℝ
  | .high => 1
  | .right => 0
  | .low => -1

structure Mark where
  pt : Point
  level : Level
  deriving DecidableEq

def Mark.side (a : Mark) := a.level.side
def Mark.score (a : Mark) := a.level.score
def Mark.x (a : Mark) := a.pt.1
def Mark.y (a : Mark) := a.pt.2

def pool (R : Finset Point) := (R ×ˢ (Finset.univ : Finset Level)).image fun z => Mark.mk z.1 z.2

@[simp] theorem mem_pool {R : Finset Point} {a : Mark} : a∈pool R ↔ a.pt∈R := by
  cases a
  simp [pool]

/-- If a column contains both inputs, the outer ends bracket it. -/
def Bracketed (B : Finset Mark) : Prop :=
  ∀a∈B,∀b∈B,b.x=a.x → b.side≠a.side → (∃l∈B,l.x<a.x) ∧ ∃r∈B,a.x<r.x

def Separate (B : Finset Mark) : Prop :=
  ∀a∈B,∀b∈B,b.x=a.x → b.side=a.side → b=a

def Winner (B : Finset Mark) (a : Mark) : Prop :=
  ∀b∈B,b.pt=a.pt → b.score≤a.score

def Exposed (B : Finset Mark) (a : Mark) : Prop :=
  a.pt∈upperVertices (B.image Mark.pt) ∧ Winner B a

theorem Mark.ext_score {a b : Mark} (eq : b.pt=a.pt) (h : b.score=a.score) : b=a := by
  rcases a with ⟨p,g⟩
  rcases b with ⟨q,k⟩
  change q=p at eq
  subst q
  cases g <;> cases k <;> first | rfl | norm_num [Mark.score,Level.score] at h

theorem Winner.lt {B : Finset Mark} {a : Mark} (ok : Winner B a)
    {b : Mark} (m : b∈B) (e : b.pt=a.pt) (ne : b≠a) : b.score<a.score :=
  lt_of_le_of_ne (ok b m e) (fun h => ne (Mark.ext_score e h))

structure Coding (R : Finset Point) where
  send : Mark → Point
  injective : Set.InjOn send (pool R)
  order : ∀a∈pool R,∀b∈pool R,a.x<b.x → (send a).1<(send b).1
  reveal : ∀B⊆pool R,Bracketed B → ∀a∈B,
    send a∈upperVertices (B.image send) ↔ Exposed B a
  general : ∀B⊆pool R,Separate B → GeneralPosition (B.image send)

end DCH.Merger.Tie

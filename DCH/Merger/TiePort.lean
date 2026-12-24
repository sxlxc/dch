module

public import DCH.Merger.TieGuard
public import DCH.Perturb.Sparse
import Mathlib.Tactic

/-! One client locator per visible coordinate. A cell contains the original point and its current internal handle. The allocation counter supplies fresh abstract names. Only live cells contribute to the resident size. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


structure Book where
  next : ℕ
  slot : ℕ → Option (Point × ℕ)

namespace Book

def blank : Book := ⟨0,fun _ => none⟩
def add (w : Book) (p : Point) (id : ℕ) : Book :=
  ⟨w.next+1,Function.update w.slot w.next (some (p,id))⟩
def redirect (w : Book) (i : ℕ) (p : Point) (id : ℕ) : Book :=
  ⟨w.next,Function.update w.slot i (some (p,id))⟩
def erase (w : Book) (i : ℕ) : Book := ⟨w.next,Function.update w.slot i none⟩

def read (w : Book) (i : ℕ) : Option Point := (w.slot i).map Prod.fst
def loc (w : Book) (name : Point → ℕ) : LocatorTable := ⟨name,w.read⟩
def size (w : Book) := {i | w.slot i≠none}.ncard

structure Issued (w : Book) (U : Set Point) (name refs : Point → ℕ) : Prop where
  get : ∀p∈U,w.slot (name p)=some (p,refs p)
  allocated : ∀p∈U,name p<w.next
  live : ∀i z,w.slot i=some z → z.1∈U ∧ i=name z.1


open Cslib.Algorithms.Lean
variable {w : Book} {name refs next : Point → ℕ} {U V : Set Point} {p q : Point}
  {i j : ℕ} {xs : List Point}

theorem initial (name refs : Point → ℕ) : Issued blank ∅ name refs :=
  ⟨fun _ h => False.elim h,fun _ h => False.elim h,fun _ _ eq => nomatch eq⟩

theorem Issued.read (a : Issued w U name refs) (m : p∈U) : w.read (name p)=some p := by
  rw [Book.read,a.get p m];rfl

theorem Issued.inj (a : Issued w U name refs) : Set.InjOn name U := by
  intro p m q n e
  exact Option.some.inj ((a.read m).symm.trans ((congrArg _ e).trans (a.read n)))

theorem Issued.space (a : Issued w (↑xs.toFinset : Set Point) name refs) : w.size≤xs.length := by
  have sub : {i | w.slot i≠none}⊆(↑(xs.toFinset.image name) : Set ℕ) := by
    intro i hi
    obtain ⟨z,eq⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨m,e⟩ := a.live _ _ eq
    exact Finset.mem_image.mpr ⟨_,m,e.symm⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_coe_finset _).le.trans
    (Finset.card_image_le.trans (List.toFinset_card_le _)))

theorem Issued.add (a : Issued w U name refs) (fresh : p∉U) :
    Issued (w.add p (refs p)) (insert p U) (Function.update name p w.next) refs := by
  have off (q : Point) (m : q∈U) : q≠p := fun e => fresh (e ▸ m)
  constructor
  · intro q m
    rcases Set.mem_insert_iff.mp m with rfl|old
    · simp [Book.add]
    · rw [Book.add,Function.update_of_ne (off q old)]
      exact (Function.update_of_ne (a.allocated _ old).ne _ _).trans (a.get _ old)
  · intro q m
    rcases Set.mem_insert_iff.mp m with rfl|old
    · simp [Book.add]
    · rw [Function.update_of_ne (off q old)]
      exact (a.allocated _ old).trans (Nat.lt_succ_self _)
  · intro i z hit
    by_cases eq : i=w.next
    · simp only [Book.add,eq,Function.update_self,Option.some.injEq] at hit
      subst z;simp [eq]
    · simp only [Book.add,Function.update_of_ne eq] at hit
      obtain ⟨m,e⟩ := a.live _ _ hit
      exact ⟨Set.mem_insert_of_mem _ m,by rw [Function.update_of_ne (off _ m),e]⟩

end Book

end DCH.Merger.Tie

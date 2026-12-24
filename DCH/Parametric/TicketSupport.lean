module

public import DCH.IntervalTree.ReportTransaction
import Mathlib.Tactic

/-! An online address dictionary may acquire new bindings between two
updates. Every cleanup and repair reads only the handles resident before
the operation or the handle explicitly passed to it. The equalities
include the measured running times. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric BTree.Addressed Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} {point next : ℕ→Point}

def Agrees (point next : ℕ→Point) (s : State H) :=
  ∀ i u,s.links.actual.owner i=some u → point i=next i

theorem place_congr (hp : VerticalHeap H D) (s : State H) (i : ℕ) (d : Option ℕ) (eq : point i=next i) :
    place hp point s i d=place hp next s i d := by cases d <;> simp [place,eq]

theorem erase_congr (hp : VerticalHeap H D) (s : State H) (i : ℕ) (eq : point i=next i) :
    erase hp point s i=erase hp next s i := by cases e : s.links.actual.owner i <;> simp [erase,e,eq]

theorem replenish_congr (hp : VerticalHeap H D) (s : State H) (xs : List ℕ) (agree : ∀ i∈xs, point i=next i) :
    replenish hp point s xs=replenish hp next s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [replenish,place_congr hp s i _ (agree i List.mem_cons_self),
      ih _ (fun k h => agree k (List.mem_cons_of_mem i h))]

theorem clean_congr (hp : VerticalHeap H D) (s : State H) (valid : Valid hp point s)
    (agree : Agrees point next s) (u : ℕ) : clean hp point s u=clean hp next s u := by
  have where_ := (clear_ok hp point s valid u).2.2.2.2.1
  simp only [clean,replenish_congr hp _ _ (fun i h => agree i u ((where_ i).mp h))]

theorem split_congr (hp : VerticalHeap H D) (b : Bounds) (s : State H)
    (valid : Valid hp point s) (agree : Agrees point next s) (e : Event) :
    split hp point b s e=split hp next b s e := by
  let mid := {s with links := (Registry.splitHomes s.links e b).ret}
  obtain ⟨reg,act,_,_⟩ := Registry.splitHomes_ok s.links valid.1 e b
  have ok : Valid hp point mid :=
    ⟨reg,valid.2.1,fun p u => by change _ ↔ ∃ i, (Registry.splitHomes s.links e b).ret.actual.owner i=_ ∧ _;rw [act];exact valid.2.2 _ _⟩
  have same : Agrees point next mid := by
    intro i u read;apply agree i u;change (Registry.splitHomes s.links e b).ret.actual.owner i=some u at read; rwa [act] at read
  have he := clean_congr hp mid ok same e.old
  dsimp only [mid] at he
  simp only [split,he]

theorem splits_congr (hp : VerticalHeap H D) (b : Bounds) (s : State H)
    (valid : Valid hp point s) (agree : Agrees point next s) (es : List Event) :
    splits hp point b s es=splits hp next b s es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    let mid := (splits hp point b s es).ret
    obtain ⟨ok,_,actual⟩ := splits_ok hp point b s valid es
    have same : Agrees point next mid := by
      intro i u read
      cases orig : s.links.actual.owner i with
      | some v => exact agree i v orig
      | none =>
        rw [show mid.links.actual.owner i=_ from actual i,orig] at read
        simp [touched] at read
    have he := split_congr hp b mid ok same e
    dsimp only [mid] at he
    simp only [splits,←ih,he]

theorem adjust_congr (hp : VerticalHeap H D) (m : Extents) (s : State H) (i : ℕ)
    (eq : point i=next i) (d : Option Placement) : adjust hp point m s i d=adjust hp next m s i d := by
  cases d with
  | none => rfl
  | some z =>
    cases own : s.links.actual.owner i with
    | none => simp only [adjust,own,place_congr hp s i _ eq]
    | some u =>
      by_cases fits_ : Sentinels.fits (m u) z.lo z.hi
      · simp [adjust,own,fits_]
      · simp only [adjust,own,fits_,ite_false,erase_congr hp s i eq,place_congr hp _ i _ eq]

theorem revise_congr (hp : VerticalHeap H D) (m : Extents) (s : State H) (i : ℕ)
    (eq : point i=next i) (d : Option Placement) : revise hp point m s i d=revise hp next m s i d := by
  simp only [revise,adjust_congr hp m s i eq d]

theorem repair_congr (hp : VerticalHeap H D) (s : State H) (valid : Valid hp point s)
    (agree : Agrees point next s) (u : ℕ) : repair hp point s u=repair hp next s u := by
  simp only [repair,clean_congr hp s valid agree u]

theorem changeLine_congr (hp : VerticalHeap H D) (m : Extents) (s : State H) (valid : Valid hp point s)
    (distinct : Distinct point s) (agree : Agrees point next s) (i : ℕ) (eq : point i=next i)
    (unique : ∀ k,s.links.actual.owner k≠none → point k=point i → k=i) (d : Option Placement) :
    changeLine hp point m s i d=changeLine hp next m s i d := by
  let mid := (revise hp point m s i d).ret
  obtain ⟨ok,_,_,act⟩ := revise_ok hp point m s valid distinct i unique d
  have same : Agrees point next mid := by
    intro k u read;by_cases hit : k=i
    · exact hit ▸ eq
    · apply agree k u
      rwa [show mid.links.actual.owner=_ from act,Function.update_of_ne hit] at read
  simp only [changeLine,←revise_congr hp m s i eq d]
  cases owner : s.links.actual.owner i with
  | none => rfl
  | some u =>
    have he := repair_congr hp mid ok same u
    dsimp only [mid] at he
    simp only [tidy,he]

end DCH.IntervalTree.BucketMemory

module

public import DCH.Unified.Merger.SmallSideMerger.ScrubLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)

namespace Scrub
open Release

variable {h g : Rows 10} {xs ys vs : List Cell} {k : Cell → ℕ}
    {top : Word} {d : Directory} {I : Inputs}

def Washed (h g : Rows 10) (top : Word) :=
  ∀ i r, h.lookup i = some r → g.lookup i = some (wash top i r)

theorem wash_same {j : Fin 10} (i : ℕ) (r : Row) (a : j ≠ 5) (b : j ≠ 6) :
    wash top i r j = r j := by
  unfold wash
  split <;> simp [a,b]

theorem back {j : Fin 10} {w : Word} (chg : Washed h g top)
    (a : j ≠ 5) (b : j ≠ 6) (prev : Back h j w xs) : Back g j w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,e⟩,tl⟩ := prev
    exact ⟨⟨_,chg _ _ l,(wash_same _ _ a b).trans e⟩,ih tl⟩

theorem thread (chg : Washed h g top) (keys : g.keys = h.keys)
    (t : Thread h k xs) : Thread g k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,n,b⟩,m,tl⟩ := t
    exact ⟨⟨_,chg _ _ l,(wash_same _ _ (by decide) (by decide)).trans n,
      (wash_same _ _ (by decide) (by decide)).trans b⟩,
      Finmap.mem_keys.mp (keys.symm ▸ Finmap.mem_keys.mpr m),ih tl⟩

theorem source (chg : Washed h g top) (src : Copy.Source h (.report 1) xs) :
    Copy.Source g (.report 1) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,e,n⟩,_,tl⟩ := src
    exact ⟨⟨_,chg _ _ l,(wash_same _ _ (by decide) (by decide)).trans e,
      (wash_same _ _ (by decide) (by decide)).trans n⟩,trivial,ih tl⟩

theorem hull {w : Word} (chg : Washed h g top) (src : Copy.Source h (.report 5) vs)
    (prev : Back h 4 w vs) (start : w ≠ .nil ∨ head vs = top) :
    Copy.Source g (.report 5) vs := by
  induction vs generalizing w with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,e,n⟩,_,tl⟩ := src
    obtain ⟨⟨v,lv,p⟩,rest⟩ := prev
    obtain rfl := Option.some.inj (l.symm.trans lv)
    have no : ¬ (r 4 = .nil ∧ .ptr c.addr ≠ top) := by
      rw [p]
      exact fun h => start.elim (fun z => z h.1) (fun z => h.2 z)
    refine ⟨⟨_,chg _ _ l,(wash_same _ _ (by decide) (by decide)).trans e,?_⟩,
      trivial,ih tl rest (.inl (by simp))⟩
    change wash top c.addr r 5 = _
    rw [wash,ite_eq_right no]
    exact n

theorem graph (raw : RawGraph d I xs ys vs h) (x : Back h 3 .nil xs)
    (v : Back h 4 .nil vs) (p : Spare h (xs ++ ys) xs vs)
    (keys : g.keys = h.keys) (chg : Washed h g (head vs)) : Graph d I xs ys vs g := by
  obtain ⟨k,a,b,eq,nd⟩ := raw.cover
  have old (i) (r) (lk : g.lookup i = some r) :
      ∃ u, h.lookup i = some u ∧ wash (head vs) i u = r := by
    have m : i ∈ h.keys := keys ▸ Finmap.mem_of_lookup_eq_some lk
    obtain ⟨u,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact ⟨u,l,Option.some.inj ((chg _ _ l).symm.trans lk)⟩
  refine ⟨⟨source chg raw.first,source chg raw.second,hull chg raw.hull v (.inr rfl),
    raw.order,raw.subset,raw.based,raw.unique,
    ⟨k,thread chg keys a,thread chg keys b,eq.trans keys.symm,nd⟩,keys ▸ raw.size,?_⟩,
    back chg (by decide) (by decide) x,back chg (by decide) (by decide) v,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i r lk f j ptr
    obtain ⟨u,l,rfl⟩ := old i r lk
    rw [keys]
    apply raw.safe _ _ l f j
    by_cases six : f = 6
    · simp [wash,six] at ptr
    simp only [wash,Function.update_of_ne six] at ptr
    split at ptr
    · by_cases five : f = 5
      · simp [five] at ptr
      rwa [Function.update_of_ne five] at ptr
    exact ptr
  · intro i r lk no f lo
    obtain ⟨u,l,rfl⟩ := old i r lk
    rw [wash_same _ _ (by omega) (by omega)]
    exact p.low _ _ l no f lo
  · intro i r lk no
    obtain ⟨u,l,rfl⟩ := old i r lk
    exact (wash_same _ _ (by decide) (by decide)).trans (p.three _ _ l no)
  · intro i r lk no
    obtain ⟨u,l,rfl⟩ := old i r lk
    exact (wash_same _ _ (by decide) (by decide)).trans (p.four _ _ l no)
  · intro i r lk f hi
    obtain ⟨u,l,rfl⟩ := old i r lk
    exact (wash_same _ _ (by omega) (by omega)).trans (p.high _ _ l f hi)
  · intro i r lk no
    obtain ⟨u,l,rfl⟩ := old i r lk
    have ne : Word.ptr i ≠ head vs := fun e => no (head_mem e.symm)
    simp +decide [wash,p.four _ _ l no,ne]
  intro i r lk
  obtain ⟨u,_,rfl⟩ := old i r lk
  simp [wash]

end Scrub
end DCH.Unified.Merger.SmallSideMerger

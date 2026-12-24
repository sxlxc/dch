module

public import DCH.Perturb.LexTransport
public import DCH.Incremental.Base
import Mathlib.Tactic

/-! A cost comparison for an opaque secondary. The two ordinary heaps
receive respectively relabeled records and the supplied coordinates.
Both updates and their respective credits are charged. A query of the
comparison structure is answered by the second heap on genuine inputs.
The symbolic online structure retains only the first heap. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Relabel
open Columns.Dictionary Cslib.Algorithms.Lean
open scoped Classical

def point (e : Key ↪o Key) (p : Point) : Point := ofLex (e (toLex p))

theorem injective (e : Key ↪o Key) : Function.Injective (point e) :=
  ofLex.injective.comp (e.injective.comp toLex.injective)

def both {H} {D : ℕ→ℕ} (hp : VerticalHeap H D) (e : Key ↪o Key) : VerticalHeap (H × H) D where
  rep h S n := hp.rep h.1 (S.image (point e)) n ∧ hp.rep h.2 S n
  empty := (hp.empty,hp.empty)
  insert h p :=
    let a := hp.insert h.1 (point e p)
    let b := hp.insert h.2 p
    ⟨(a.ret,b.ret),a.time+b.time+1⟩
  delete h p :=
    let a := hp.delete h.1 (point e p)
    let b := hp.delete h.2 p
    ⟨(a.ret,b.ret),a.time+b.time+1⟩
  vertical h t := hp.vertical h.2 t
  potential h := hp.potential h.1+hp.potential h.2
  space h := hp.space h.1+hp.space h.2+1
  factor := 2*hp.factor+2
  empty_rep := ⟨by simpa using hp.empty_rep,hp.empty_rep⟩
  empty_credit := by simp [hp.empty_credit]
  space_bound := by
    intro h S n hh
    have a := hp.space_bound hh.1
    have b := hp.space_bound hh.2
    change _+_+1 ≤ (2*hp.factor+2)*(1+n)
    nlinarith only [a,b,Nat.zero_le n]
  insert_ok := by
    intro h S n hs a fresh
    have nf : point e a ∉ S.image (point e) := by simpa [(injective e).mem_finset_image] using fresh
    obtain ⟨ra,ta⟩ := hp.insert_ok hs.1 _ nf
    obtain ⟨rb,tb⟩ := hp.insert_ok hs.2 _ fresh
    have positive : 1 ≤ logBudget (n+1) := Nat.le_add_right 1 _
    refine ⟨⟨by simpa only [Finset.image_insert] using ra,rb⟩,?_⟩
    change (hp.insert _ _).time+(hp.insert _ _).time+1+(_+_) ≤ _+_+(2*hp.factor+2)*_
    nlinarith only [ta,tb,positive]
  delete_ok := by
    intro h S n hs a mem
    obtain ⟨ra,ta⟩ := hp.delete_ok hs.1 _ (Finset.mem_image_of_mem (point e) mem)
    obtain ⟨rb,tb⟩ := hp.delete_ok hs.2 _ mem
    have same : (S.erase a).image (point e)=(S.image (point e)).erase (point e a) := by
      ext p
      simp only [Finset.mem_image,Finset.mem_erase]
      constructor
      · rintro ⟨q,⟨ne,mem⟩,rfl⟩; exact ⟨fun eq => ne (injective e eq),q,mem,rfl⟩
      · rintro ⟨ne,q,mem,rfl⟩; exact ⟨q,⟨fun eq => ne (congrArg _ eq),mem⟩,rfl⟩
    refine ⟨⟨same ▸ ra,rb⟩,?_⟩
    change (hp.delete _ _).time+(hp.delete _ _).time+1+(_+_) ≤ _+_+(2*hp.factor+2)*_
    nlinarith only [ta,tb,Nat.zero_le (D n)]
  vertical_ok := by
    intro h S n ok t
    obtain ⟨v,c⟩ := hp.vertical_ok ok.2 t
    exact ⟨v,c.trans (Nat.mul_le_mul_right _ (by omega))⟩

end DCH.Parametric.Relabel

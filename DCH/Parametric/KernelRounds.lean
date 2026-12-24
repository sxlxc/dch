module

public import DCH.Parametric.KernelHeap
public import DCH.Queries.Dynamic

/-! Apply the fixed-epoch construction twice, beginning with the
implemented insertion-only upper chain and rebuild-on-delete base.
Both arbitrary-line contact and directional minimizer queries survive
the second round. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric
open Kinetic IntervalTree Primal Cslib.Algorithms.Lean
open scoped Classical

theorem boost_mono {E : ℕ→ℕ} (mon : Monotone E) : Monotone (boost E) :=
  fun _ _ le => Nat.add_le_add (Nat.pow_le_pow_left (mon (Nat.pow_le_pow_left (Rebuild.logBudget_mono le) 4)) 2) (Rebuild.logBudget_mono le)

def Heap.reprice {H E F} (h : Heap H E) (k : ℕ) (bound : ∀ n,E n≤k*F n) : Heap H F :=
  let C := (k+1)*h.factor
  have save : h.factor≤C := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  { h with
    factor := C
    space_bound := fun ok => (h.space_bound ok).trans (Nat.mul_le_mul_right _ save)
    insert_ok := fun ok p fresh =>
      let a := h.insert_ok ok p fresh
      ⟨a.1,a.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ save) _)⟩
    delete_ok := fun {s S n} ok p live => by
      obtain ⟨good,pay⟩ := h.delete_ok ok p live
      have cap := Nat.mul_le_mul_left h.factor (bound n)
      refine ⟨good,pay.trans (Nat.add_le_add_left ?_ _)⟩
      change h.factor*(E n+1)≤(k+1)*h.factor*(F n+1)
      nlinarith only [cap,Nat.zero_le (h.factor*F n),Nat.zero_le (k*h.factor)]
    vertical_ok := fun ok x => let a := h.vertical_ok ok x;⟨a.1,a.2.trans (Nat.mul_le_mul_right _ save)⟩
    contact_ok := fun ok q => let a := h.contact_ok ok q;⟨a.1,a.2.trans (Nat.mul_le_mul_right _ save)⟩ }

def makeRound {H E} (h : Heap H E) (dir : Stores.Directional h) (mon : Monotone E)
    (build : ∀ {H : Type} {E : ℕ→ℕ} (source : Heap H E), Stores.Directional source → Monotone E →
      Σ S : ℕ→Type,EpochKernel S E) : Σ H' : Type,{ h : Heap H' (boost E) // Stores.Directional h } :=
  let k := build h dir mon
  ⟨k.2.Store,k.2.heap mon,k.2.directional mon⟩

def twoRounds
    (build : ∀ {H : Type} {E : ℕ→ℕ} (source : Heap H E), Stores.Directional source → Monotone E →
      Σ S : ℕ→Type,EpochKernel S E) : Σ H : Type,{ h : Heap H logBudget // Stores.Directional h } :=
  let mono : Monotone (fun n => n*logBudget n) := fun _ _ le => Nat.mul_le_mul le (Rebuild.logBudget_mono le)
  let r := makeRound baseHeap baseVertical_directional mono build
  let s := makeRound r.2.1 r.2.2 (boost_mono mono) build
  let first := first_round_bound.choose_spec
  let done_ := second_round_bound first
  ⟨s.1,s.2.1.reprice done_.choose done_.choose_spec,s.2.2⟩

end DCH.Parametric

module

public import DCH.Queries.Machine.VerticalFold
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Link an ordinary secondary lookup into the vertical path fold. The
callee sees the handle and the homogeneous probe in its three public
registers. Register relocation protects the accumulated answer and stack. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.VerticalFold
open PointerMachine IntervalTree

/-- Insert the twelve registers used by the fold between the three
input/output ports and the callee's private register bank. -/
def secondaryLayout (K : ℕ) : Fin (3+K) ↪ Fin (15+K) where
  toFun := Fin.addCases (motive:=fun _ => Fin (15+K))
    (fun j => Fin.castAdd K (Fin.castAdd 12 j)) (Fin.natAdd 15)
  inj' := by
    intro a b
    refine Fin.addCases (fun x => ?_) (fun x => ?_) a <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) b <;> simp
    · exact Fin.castAdd_inj.mp
    all_goals intro h; have := congrArg Fin.val h; simp at this; omega

@[simp] theorem secondary_port (j : Fin 3) :
    secondaryLayout K (Fin.castAdd K j) = Fin.castAdd K (Fin.castAdd 12 j) := by simp [secondaryLayout]

private theorem private_slot (j : Fin 15) (lo : 3 ≤ j.val) (i : Fin (3+K)) :
    secondaryLayout K i ≠ Fin.castAdd K j := by
  refine Fin.addCases (fun k eq => ?_) (fun k eq => ?_) i
  · have hv := congrArg Fin.val eq
    simp at hv
    omega
  · have hv := congrArg Fin.val eq
    simp [secondaryLayout] at hv
    omega

def smallPort (K : ℕ) (j : Fin 3) := Fin.castAdd K j

def SmallReply (s : Store (3+K) F) : Option Point → Prop
  | none => s.reg (smallPort K 0)=.nil
  | some p => s.reg (smallPort K 0)=.scalar 0 ∧ s.reg (smallPort K 1)=.scalar p.1 ∧
      s.reg (smallPort K 2)=.scalar p.2

/-- The localized query specification charges temporary allocations at their
actual peak. All records live at entry have their original contents at exit. -/
def Lookup (Q : Routine (3+K) 4) (domain : ℕ → Prop) (resident : ℕ → Finset Point)
    (base : HeapFrame.Rows 4) (time : ℕ → ℕ) (peakExtra : ℕ) :=
  ∀ (s : Store (3+K) 4) i n d, domain i → 0<d →
    (∀ j row, base.lookup j=some row → s.heap.lookup j=some row) →
    s.reg (smallPort K 0)=.ptr i → s.reg (smallPort K 1)=.scalar n → s.reg (smallPort K 2)=.scalar d →
    ∃ t ans, Q.Runs s t (time i) (s.size+peakExtra) ∧ t.heap=s.heap ∧
      SmallReply t ans ∧ DirectionalAnswer (resident i) (n/d) ans

theorem install_secondary {Q : Routine (3+K) 4} {domain resident base time peakExtra}
    (ok : Lookup Q domain resident base time peakExtra) :
    Secondary (RegisterMap.program Q (secondaryLayout K)) domain resident base time peakExtra := by
  intro s i n d residentAt positive held handle num den
  let m := RegisterMap.gather (secondaryLayout K) s
  have entry (j : Fin 3) : m.reg (smallPort K j)=s.base.reg (Fin.castAdd 12 j) := by
    simp [m,RegisterMap.gather,smallPort,Function.comp_def,Store.base]
  obtain ⟨t,a,run,heap,out,ans⟩ := ok m i n d residentAt positive held
    ((entry 0).trans handle) ((entry 1).trans num) ((entry 2).trans den)
  let u := RegisterMap.store (secondaryLayout K) s.reg t
  have actual := RegisterMap.runs Q (secondaryLayout K) s.reg run
  rw [show RegisterMap.store (secondaryLayout K) s.reg m=s from RegisterMap.store_gather ..] at actual
  have val (j : Fin 3) : u.base.reg (Fin.castAdd 12 j)=t.reg (smallPort K j) := by
    change RegisterMap.words (secondaryLayout K) s.reg t.reg (Fin.castAdd K (Fin.castAdd 12 j))=_
    rw [←secondary_port,RegisterMap.inside]; rfl
  refine ⟨u,a,actual,heap,?_,ans,?_⟩
  · cases a with
    | none => exact (val 0).trans out
    | some p => exact ⟨(val 0).trans out.1,(val 1).trans out.2.1,(val 2).trans out.2.2⟩
  · intro j usable
    exact RegisterMap.outside _ _ _ (private_slot j (by omega))

end DCH.Primal.Physical.VerticalFold

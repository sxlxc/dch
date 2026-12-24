module
public import DCH.Unified.Merger.SplitterFast.Open
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


theorem pop_fee {w p q n : ℕ} (fee : w+C_pot_del*q ≤ C_pot_del*p+C_del+16) :
    w+(scale*q + sizeCredit (n-1)) ≤ scale*p + sizeCredit n + C_mut := by
  have a := delete_amortized fee
  rw [openPotential,openPotential,Nat.mul_comm C_pot_ins C_pot_del] at a
  change w+scale*q ≤ scale*p+_ at a
  have := sizeCredit_delete n
  unfold C_mut;omega

variable {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}

theorem deleteMin_ready_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) (nil : s.reg 27 = .nil)
    (unit : s.reg 28 = .scalar 1) :
    let us := es.tail
    let x := es.head?
    ∃ t q g w, popMin.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧ w + openPhi us q ≤ openPhi es p + C_mut := by
  obtain ⟨xs,rfl,a⟩ := readyOfRep b heap d nil unit
  obtain ⟨t,q,g,w,run,u,k,v,fee⟩ := popMin_runs a
  refine ⟨t,q,g,w,run,u.heap,u.disj,?_,?_,?_,?_⟩
  · simpa [values] using u.rep
  · simpa [values,keyWord,Function.comp_def] using k
  · simpa [values,payWord,Function.comp_def] using v
  · simpa [openPhi,values] using pop_fee (n:=xs.length) fee

theorem deleteMax_ready_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) (nil : s.reg 27 = .nil)
    (unit : s.reg 28 = .scalar 1) :
    let us := es.dropLast
    let x := es.getLast?
    ∃ t q g w, popMax.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧ w + openPhi us q ≤ openPhi es p + C_mut := by
  obtain ⟨xs,rfl,a⟩ := readyOfRep b heap d nil unit
  obtain ⟨t,q,g,w,run,u,k,v,fee⟩ := popMax_runs a
  refine ⟨t,q,g,w,run,u.heap,u.disj,?_,?_,?_,?_⟩
  · simpa [values] using u.rep
  · simpa [values,keyWord,Function.comp_def] using k
  · simpa [values,payWord,Function.comp_def] using v
  · simpa [openPhi,values] using pop_fee (n:=xs.length) fee

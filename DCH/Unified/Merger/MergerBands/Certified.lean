module

public import DCH.Unified.Merger.MergerBands.Pair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Init
open SymbolicCreate PerturbBridge Seeding Overlay Renew

/-- This relation concerns only the individual physical inputs to the
shortcut passes. It does not mention gap columns or shortcut outputs. -/
def Matches (t : Params) (A B : List Point) (bs : List Gaps.Band) : Prop :=
  (∀ g ∈ bs.flatMap Gaps.Band.gaps, g.denominatorsNeZero t) ∧
  ∃ V, (initializeSelected A B).1 = some V ∧
    List.Forall₂ (Gaps.Band.Matches t V) bs (realBands A B)

def Produced (t : Params) (A B : List Point) (V : List TaggedPoint)
    (bs : List Gaps.Band) (ha : A = UpperChain A.toFinset) : Prop :=
  ∃ b : Directional A B ha, b.Runs ∧ b.Correct ∧
    List.Forall₂ (fun (c : SymShortcut) (k : Shortcut) =>
      k.left = c.left.eval t ∧ k.right = c.right.eval t) (batch V bs).result.2 b.out.cuts ∧
    symCreateFamily t (batch V bs).result = b.out.cuts.toFinset ∧
    ∃ gs : List (MarkerGap A.toFinset B.toFinset ∅),
      gs.map (fun m => (m.lo.1,m.hi.1)) = columns b.out ∧
      InitialFamily A.toFinset B.toFinset gs b.out.cuts

theorem realize {t : Params} {A B : List Point} {V : List TaggedPoint} {bs : List Gaps.Band}
    (legal : (Inputs.mk A B).Legal) (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (sep : Disjoint A.toFinset B.toFinset) (src : V.map (·.eval t) = B)
    (h : Matches t A B bs) (ok : Certifies V bs t) :
    Produced t A B V bs legal.1 ∧ (batch V bs).size ≤ B.length+4*(1+A.length+B.length) := by
  obtain ⟨b,run,correct⟩ := Directional.build legal gp sep
  obtain ⟨den,z,eq,rows⟩ := h
  have init := run.start
  simp only [initialReal,eq,Option.some.injEq] at init
  have align : List.Forall₂ (Gaps.Band.Matches t b.out.selections) bs b.out.bands := by
    rw [correct.actual,show b.out.selections = z from congrArg Batch.selections init.symm]
    exact rows
  obtain ⟨order,cuts,gs,mapped,bound,family⟩ := ok legal b gp sep run correct den align src
  have len := congrArg List.length ((Gaps.eval_initial legal gp sep run correct align).trans mapped.symm)
  rw [List.length_map,List.length_map] at len
  refine ⟨⟨b,run,correct,order,cuts,gs,mapped,family⟩,?_⟩
  have nv := congrArg List.length src
  rw [List.length_map] at nv
  simpa [batch,initial,Renew.Window.size,nv,len] using Nat.add_le_add_left bound B.length

def Realization (I : Inputs) (bs cs : List Gaps.Band) (t : Params) :=
  let J := evaluated t I
  ∃ ok : J.Legal,
    Produced t J.left J.right (east I) bs ok.1 ∧ Produced t J.right J.left (west I) cs ok.2

theorem realize_pair {I : Inputs} {bs cs : List Gaps.Band} (legal : I.Legal)
    (records : ∀ᶠ t in levels, let J := evaluated t I
      Matches t J.left J.right bs ∧ Matches t J.right J.left cs)
    (cert : ∀ᶠ t in levels, Certifies (east I) bs t ∧ Certifies (west I) cs t) :
    (∀ᶠ t in levels, Realization I bs cs t) ∧
    (batch (east I) bs).size + (batch (west I) cs).size ≤ 80*(1+I.left.length+I.right.length) := by
  suffices h : ∀ᶠ t in levels, Realization I bs cs t ∧
      (batch (east I) bs).size + (batch (west I) cs).size ≤ 80*(1+I.left.length+I.right.length) by
    exact ⟨h.mono (fun _ x => x.1),h.exists.choose_spec.2⟩
  filter_upwards [supported I.points,records,cert] with t support recs good
  obtain ⟨hs,C,hc⟩ := support
  let J := evaluated t I
  have sub := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have ok := hs.legal (Finset.Subset.refl _) legal
  have valid : J.Legal := by rw [show J = _ from paint t I C hc];exact C.legal sub ok _
  have gp : GeneralPosition J.points := by rw [show J = _ from paint t I C hc];exact C.gp sub ok _
  have sep : Disjoint J.left.toFinset J.right.toFinset := by
    rw [show J = _ from paint t I C hc];exact C.disjoint sub _
  have swap : (Inputs.mk J.right J.left).Legal := ⟨valid.2,valid.1⟩
  obtain ⟨x,l⟩ := realize (A:=J.left) (B:=J.right) valid gp sep rfl recs.1 good.1
  obtain ⟨y,r⟩ := realize swap (by rw [Finset.union_comm];exact gp) sep.symm rfl recs.2 good.2
  have a : J.left.length = I.left.length+4 := by simp [J,evaluated,west,wrap]
  have b : J.right.length = I.right.length+4 := by simp [J,evaluated,east,wrap]
  exact ⟨⟨valid,x,y⟩,by omega⟩

end Init
end DCH.Unified.Merger.MergerBands

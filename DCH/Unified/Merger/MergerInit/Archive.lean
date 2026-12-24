module

public import DCH.Unified.Merger.MergerInit.PackLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

open Machine

def input := high (colMap regLeft)
def archive : Machine.Code := seq (lift bands) (seq (rCopy input (low 0)) mark)

def selected (I : Inputs) (d : Bool) := greedy none (Ray.stream I d)
def bandCells (I : Inputs) (d : Bool) :=
  (selected I d).reverse.flatMap marker ++ (initialBands I d).flatMap band
def cutCells (I : Inputs) (d : Bool) := ((cuts I d).map cut).reverse

theorem selected_spec {I : Inputs} (legal : I.Legal) (d : Bool) :
    ∀ᶠ t in levels, let J := evaluated t I
      ∃ V, (initializeSelected (J.side d) (J.side (!d))).1 = some V ∧
        List.Forall₂ (Agrees I.points t) (selected I d) V := by
  filter_upwards [Ray.stream_correct legal d,accurate I.points,supported I.points] with t rows cmp support
  obtain ⟨hs,C,hc⟩ := support
  let J := evaluated t I
  have ok : J.Legal := by
    rw [show J = _ from paint t I C hc]
    exact C.legal (Tie.confined (Tie.guards t.1) (Finset.Subset.refl _)) (hs.legal (Finset.Subset.refl _) legal) _
  have leg : (Inputs.mk (J.side d) (J.side (!d))).Legal := by
    cases d
    · exact ok
    exact ⟨ok.2,ok.1⟩
  obtain ⟨V,eq,a,_⟩ := greedy_initial leg cmp rows
  exact ⟨V,eq,a⟩

private theorem budget (c n g m : ℕ) (hn : 0 < n) (hg : g ≤ 16*n) (hm : m ≤ 4*n) :
    177*g+5+1+(1+1+((c+270)*m+3)) ≤ (4*c+4000)*n := by
  have le := Nat.mul_le_mul_left c hm
  rw [Nat.add_mul c,Nat.add_mul (4*c),Nat.mul_assoc 4]
  rw [Nat.mul_left_comm c 4] at le
  omega

theorem archive_runs {s : State} {I : Inputs} {d : Bool}
    (bs : Gaps.Records s.heap (s.reg (low 0)) (initialBands I d))
    (ms : Selection.Candidates s.heap (s.reg input) (Ray.stream I d)) :
    let n := 1+I.left.length+I.right.length
    ∃ t, archive.Runs s t ((4*symCmpXClock+4000)*n) (s.size+88*n) ∧
      Out s.heap t.base (bandCells I d) := by
  let a := s.base (R:=16) (K:=K)
  let e := s.extra (R:=16) (K:=K)
  obtain ⟨u,go,b⟩ := bands_runs (s:=a) bs
  have first := bands.bank_runs e go
  unfold a e at first
  rw [Store.extend_base] at first
  let v := u.put 0 (s.reg input)
  have keep : Out s.heap v _ := b.keep rfl (by simp +decide [v,Store.put]) (by simp +decide [v,Store.put])
  obtain ⟨t,run,out⟩ := mark_runs keep (ms:=Ray.stream I d) (by simpa [v,Store.put] using ms)
  obtain ⟨f,three⟩ := run e
  have cp := rCopy_runs (u.extend e) input (low 0)
  have changeReg : (u.extend e).put (low 0) ((u.extend e).reg input) = v.extend e := by
    have eq : (u.extend e).reg input = s.reg input := (Banks.right_reg ..)
    rw [eq]
    simp only [Store.put,Store.extend,v,Store.mk.injEq,and_true]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · by_cases h : j = 0 <;> simp [low,h]
    have ne : Fin.natAdd 16 j ≠ low 0 := by
      intro he;have hv := congrArg Fin.val he;change 16+j.val = 0 at hv;omega
    rw [Function.update_of_ne ne];simp
  rw [changeReg] at cp
  have all := Routine.seq_runs (low 8) first (Routine.seq_runs (low 8) cp three)
  have len : (Ray.stream I d).length ≤ 4*(1+I.left.length+I.right.length) := by
    apply (Sweep.length_markers ..).trans
    cases d <;> simp [source,east,west,wrap] <;> omega
  have g := (lengths I d).2
  have su := go.output_size
  have sv : v.size = u.size := rfl
  have sa : a.size = s.size := rfl
  refine ⟨_,all.mono (budget _ _ _ _ (by omega) g len) ?_,?_⟩
  · change max (a.size+_) (max u.size (v.size+_)) ≤ _;omega
  rw [Store.base_extend];exact out

end Packed
end DCH.Unified.Merger.MergerInit

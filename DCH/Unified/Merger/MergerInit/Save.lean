module

public import DCH.Unified.Merger.MergerInit.Store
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

abbrev Size := N+N
def eReg (i : Fin N) := Fin.castAdd N i
def wReg := Banks.right N N
def save := Banks.join side side cutIn
def view (I : Inputs) (r : Fin Size → Word) : List Item :=
  [(r (wReg bandOut),bandCells I false),(r (wReg cutOut),cutCells I false),
   (r (eReg bandOut),bandCells I true),(r (eReg cutOut),cutCells I true)]

private theorem bound (a k : ℕ) (p : 0 < k) : a*k+1+a*k ≤ (2*a+1)*k := by
  rw [Nat.add_mul,Nat.mul_assoc];omega

theorem save_runs {s : Store Size 10} {I : Inputs}
    (x : Ports I true s.heap (fun i => s.reg (eReg i)))
    (y : Ports I false s.heap (fun i => s.reg (wReg i))) :
    let n := 1+I.left.length+I.right.length
    ∃ t, save.Runs s t ((2*(4*symCmpXClock+4700)+1)*n) (s.size+208*n) ∧
      Lists s.heap t.heap (view I t.reg) := by
  let u := s.base (R:=N) (K:=N)
  let b := s.extra (R:=N) (K:=N)
  obtain ⟨v,go,one⟩ := side_runs (s:=u) x
  let w : Store N 10 := ⟨b,v.heap⟩
  obtain ⟨t,run,two⟩ := side_runs (s:=w) (y.mono one.inc)
  have all := Banks.runs (b:=b) cutIn go run
  rw [show Banks.store u.reg b u.heap = s from Store.extend_base _] at all
  have su : u.size = s.size := rfl
  have sw : w.size = v.size := rfl
  have sv := go.output_size
  refine ⟨_,all.mono (bound _ _ (by omega)) (by omega),?_⟩
  simp only [view,eReg,wReg,Banks.right_reg,Banks.left_reg]
  exact two.append one

def wires : List (Connect.Link Family.Total Size) :=
  [(Family.LCut,wReg cutIn),(Family.LBand,wReg bandIn),(Family.LMarkers,wReg markerIn),
   (Family.RCut,eReg cutIn),(Family.RBand,eReg bandIn),(Family.RMarkers,eReg markerIn)]

theorem apart {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Banks.right m n j := by
  intro e;have z := congrArg Fin.val e
  change i.val = m+j.val at z;omega

private theorem wired {I : Inputs} {f : Rows 10} {s : Store Family.Total 10}
    (a : Family.Products I s f) (b : Fin Size → Word) :
    let r := Connect.load s.reg b wires
    Ports I true s.heap (fun i => r (eReg i)) ∧ Ports I false s.heap (fun i => r (wReg i)) := by
  have x : cutIn ≠ bandIn := apart _ _
  have y : cutIn ≠ markerIn := apart _ _
  have z : bandIn ≠ markerIn := fun e => apart _ _ ((Banks.right _ _).injective e)
  have cross (i j : Fin N) : wReg i ≠ eReg j := (apart _ _).symm
  have w {i j : Fin N} (ne : i ≠ j) : wReg i ≠ wReg j := fun e => ne (wReg.injective e)
  have l {i j : Fin N} (ne : i ≠ j) : eReg i ≠ eReg j :=
    fun e => ne (Fin.ext (congrArg (@Fin.val Size) e))
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    simp [Connect.load,wires,
      cross,w x,w y,w z,l x,l y,l z]
  · exact a.eastCuts
  · exact a.eastBands
  · exact a.eastMarkers
  · exact a.westCuts
  · exact a.westBands
  · exact a.westMarkers

theorem fromProducts {I : Inputs} {f : Rows 10} {s : Store Family.Total 10}
    (a : Family.Products I s f) (b : Fin Size → Word) :
    let n := 1+I.left.length+I.right.length
    ∃ t, save.Runs ⟨Connect.load s.reg b wires,s.heap⟩ t
        ((2*(4*symCmpXClock+4700)+1)*n) (s.size+208*n) ∧
      ∃ extra, extra.Disjoint f ∧ Lists ∅ extra (view I t.reg) ∧
        Piles (extra ∪ f) t.heap (heads s.reg Family.allSlots) := by
  obtain ⟨x,y⟩ := wired a b
  obtain ⟨t,r,l⟩ := save_runs (s:=⟨Connect.load s.reg b wires,s.heap⟩) x y
  obtain ⟨e,eq,d,lists⟩ := l.split
  obtain ⟨g,he,dg,st⟩ := a.piles.split
  change e.Disjoint s.heap at d
  rw [he,rows_disjoint_union_right] at d
  refine ⟨t,r,e,d.2,lists,?_⟩
  rw [eq,he,← rows_union_assoc,rows_union_comm d.1,rows_union_assoc]
  exact st.frame (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm d.1,dg⟩)

end Packed
end DCH.Unified.Merger.MergerInit

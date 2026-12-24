module
public import DCH.Unified.Merger.ColumnRay.PaddedTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def buildPaddedRoutine : Program := .seq (port 27) preparePads buildColumnTreeRoutine
def releasePaddedRoutine := releaseColumnTreeRoutine
def paddedRate := C_col_build + rate_col*C_col_phi + 3*sizeRate + 70

def PaddedBuilt (s : StoreCol) (vs : List Loc) (n : ℕ) :=
  ∃ t h q k, buildPaddedRoutine.Runs s t k (s.size + C_col_space*(1+n)) ∧
    t.heap = h ∪ s.heap ∧ h.Disjoint s.heap ∧ Padded t vs q h ∧
    k + reserve n q ≤ paddedRate*(1+n)

variable {s : StoreCol} {x : Data} {b : Bool} {pre vs post : List Loc}
  {I : Inputs} {H : Finset Point}

theorem buildPadded_of_padding (live : Direct.Live x s.heap b)
    (eq : x.lane b = pre ++ vs ++ post) (ptr : (low s).reg 31 = Direct.first (vs ++ post))
    (stop : (low s).reg 30 = Direct.first post) {l m r} (p : Padding vs l m r) :
    PaddedBuilt s vs vs.length := by
  obtain ⟨u,g,go,hu,pad,slots,a,c⟩ := preparePads_runs live eq ptr stop p
  have e : x.lane b = (pre++l) ++ m ++ (r++post) := by simp [eq,p.parts]
  obtain ⟨t,h,q,k,run,hp,ds,rep,w,pot,save⟩ :=
    buildColumnTreeRoutine_saved (s:=u) (hu.symm ▸ live) e a c p.sorted
  have len : m.length ≤ vs.length := by simp [p.parts];omega
  have le := Nat.mul_le_mul_left C_col_build (Nat.succ_le_succ len)
  have credit := Nat.mul_le_mul_left rate_col pot
  rw [←Nat.mul_assoc] at credit
  have more := Nat.mul_le_mul_left (rate_col*C_col_phi) (Nat.succ_le_succ len)
  have cost := reserve_linear vs.length q
  have keep : bankRegs t = bankRegs u := funext fun _ => congrFun save _
  refine ⟨_,_,_,_,(Routine.seq_runs (port 27) go run).mono le_rfl ?_,hp.trans (by rw [hu]),
    hu ▸ ds,⟨g,m,pad,by rw [keep];exact slots,rep⟩,?_⟩
  · simp [Store.size,hu,C_col_space,len]
  simp only [paddedRate,Nat.add_mul,Nat.mul_add,Nat.mul_succ] at le more w credit ⊢
  omega

theorem buildPaddedRoutine_runs (legal : I.Legal) (src : (x.lane b).map Loc.point = source I H b)
    (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = Direct.first (vs ++ post))
    (stop : (low s).reg 30 = Direct.first post) : PaddedBuilt s vs vs.length := by
  obtain ⟨_,_,_,pad⟩ := lane_padding legal src (vs:=vs)
    (by rw [eq];exact (List.sublist_append_right pre vs).trans (List.sublist_append_left _ _))
  exact buildPadded_of_padding live eq ptr stop pad

theorem releasePaddedRoutine_runs {q : ℕ} {o f : Rows} (tree : Padded s vs q o)
    (heap : s.heap = o ∪ f) (sep : o.Disjoint f) :
    ∃ t, releasePaddedRoutine.Runs s t (C_col_free*(1+vs.length)) s.size ∧ t.heap = f := by
  obtain ⟨g,m,p,_,core⟩ := tree.model
  obtain ⟨t,go,out⟩ := releaseColumnTreeRoutine_runs (s:=s) core heap sep
  exact ⟨t,go.mono (by simp [columns,p.parts,C_col_free];omega) le_rfl,out⟩

open CertRefine.PerturbBridge (guardPt)
theorem gates_build {a c : Loc} (left : a.point = guardPt .gate false)
    (right : c.point = guardPt .gate true)
    (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ [a,c] ++ post)
    (ptr : (low s).reg 31 = .ptr a.addr) (stop : (low s).reg 30 = Direct.first post) :
    [a,c].map key = [0,0] ∧ PaddedBuilt s [a,c] 2 := by
  refine ⟨by simp [key,left,right,guardPt],buildPadded_of_padding live eq ptr stop
    (l:=[a]) (m:=[]) (r:=[c]) ⟨rfl,?_,by simp,?_,by simp,by simp,.nil⟩⟩
  · norm_num [West,left,pad,guardPt,boundaryIdx]
  norm_num [East,right,pad,guardPt,boundaryIdx]

theorem paddedPatch_runs {τ : Params} {v : SpliceView}
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I H b)
    (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = Direct.first (vs ++ post)) (stop : (low s).reg 30 = Direct.first post)
    (view : vs.map (Loc.eval τ) = v.patch) : PaddedBuilt s vs v.patch.length := by
  rw [←view,List.length_map];exact buildPaddedRoutine_runs legal src live eq ptr stop

theorem paddedOpenColumns_runs {τ : Params} {lo hi : ℝ} {T : Finset Point}
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I H b)
    (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = Direct.first (vs ++ post)) (stop : (low s).reg 30 = Direct.first post)
    (view : vs.map (Loc.eval τ) = (UpperChain T).filter (fun p => decide (p.1 ∈ Set.Ioo lo hi))) :
    PaddedBuilt s vs (openColumns (UpperChain T) lo hi) := by
  rw [openColumns,List.countP_eq_length_filter,←view,List.length_map]
  exact buildPaddedRoutine_runs legal src live eq ptr stop

end DCH.Unified.Merger.ColumnRay

module

public import DCH.Unified.Merger.MergerInit.Piles
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

def initialBands (I : Inputs) (side : Bool) := records I side (Ray.stream I side)

theorem initialBands_spec {I : Inputs} (leg : I.Legal) (side : Bool) :
    let bs := initialBands I side
    (∀ g ∈ bs.flatMap Gaps.Band.gaps, ∀ p ∈ g.points, p ∈ activePool I.points) ∧
    ∀ᶠ t in levels, let J := evaluated t I
      Init.Matches t (J.side side) (J.side (!side)) bs :=
  records_certified leg (Ray.stream_correct leg side)

abbrev DRegs := width+width+width
abbrev DState := Store DRegs 10
def DRoot : Fin DRegs := Fin.castAdd width (Fin.castAdd width (Machine.low 9))
def DMarkers : Fin DRegs := Fin.castAdd width (Banks.right width width (Machine.low 0))

theorem candidates_mono {h g : Rows 10} {w ms} (a : Selection.Candidates h w ms)
    (inc : HeapSub h g) : Selection.Candidates g w ms := by
  induction a with
  | nil => exact .nil
  | cons lk o l r _ ih =>
    exact .cons (inc _ _ lk) (Selection.col_mono o inc) (Selection.col_mono l inc) (Selection.col_mono r inc) ih

def DHead : Fin DRegs := Banks.right (width+width) width (Machine.low 10)
def DSlots := rightSlots (width+width) selectedSlots ++
  leftSlots width (rightSlots width candidatesSlots ++ leftSlots width boundsSlots)

def links : List (Connect.Link (width+width) width) :=
  [(Banks.right width width (Machine.low 0),Machine.low 0),
    (Fin.castAdd width (Machine.low 1),Machine.low 1)]

def directionRoutine (side : Bool) : Routine DRegs 10 :=
  Connect.link (Banks.feed (buildBandRecordsRoutine side) (scanCandidatesRoutine side)
    (Machine.low 9) (Machine.low 9)) Selection.routine (Machine.low 8) links

def dirRate := bandRate + (9*Sweep.rate+4) + (Selection.rate+2)*12 + 30

private theorem work_bound (a b c n x : ℕ) (lo : 0 < n) (le : x ≤ 12*n) :
    a*n+1+(1+1+b*n)+1+(2*2+1+(c*x+13)) ≤ (a+b+c*12+30)*n := by
  have size := Nat.mul_le_mul_left c le
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc c]
  omega

theorem directionRoutine_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (side : Bool) (s : DState) (legal : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base s.heap) (ptr : s.reg DRoot = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, (directionRoutine side).Runs s t (dirRate*n) (s.size+44*n) ∧
      Piles s.heap t.heap (heads t.reg DSlots) ∧
      Gaps.Records t.heap (t.reg DHead) (initialBands I side) ∧ t.reg DRoot = .ptr root ∧
      Selection.Candidates t.heap (t.reg DMarkers) (Ray.stream I side) := by
  let u := s.base (R:=width+width) (K:=width)
  let v := u.base (R:=width) (K:=width)
  let b := u.extra (R:=width) (K:=width)
  let c := s.extra (R:=width+width) (K:=width)
  obtain ⟨x,one,rows,root',_⟩ := buildBandRecordsRoutine_runs side v legal src inc ptr
  let w : State := Store.put ⟨b,x.heap⟩ (Machine.low 9) (x.reg (Machine.low 9))
  obtain ⟨y,two,out⟩ := scanCandidatesRoutine_runs side w src
    (fun _ _ l => rows.inc _ _ (inc _ _ l)) (by simp [w,Store.put,root'])
  have first := Banks.feed_runs (b:=b) (Machine.low 9) (Machine.low 9) one two
  let a := Banks.store x.reg y.reg y.heap
  let m : State := ⟨Connect.load a.reg c links,y.heap⟩
  obtain ⟨h,_,tape⟩ := rows.parts
  have stack : Piles x.heap y.heap (heads y.reg candidatesSlots) := candidates_piles out
  have g : Selection.Bounds m.base.heap (m.base.reg 1) (windows (events I side)) := by
    change Selection.Bounds y.heap (m.reg (Machine.low 1)) _
    rw [show m.reg (Machine.low 1) = x.reg (Machine.low 1) by simp [m,a,Connect.load,links]]
    exact Selection.Bounds.ofTape tape stack.inc
  have f : Selection.Candidates m.base.heap (m.base.reg 0) (Ray.stream I side) := by
    change Selection.Candidates y.heap (m.reg (Machine.low 0)) _
    rw [show m.reg (Machine.low 0) = y.reg (Machine.low 0) by
      simp [m,a,Connect.load,links,Machine.low]]
    exact out.stream
  obtain ⟨z,run,own,rec⟩ := Selection.routine_runs g f
  obtain ⟨extra,three⟩ := run (m.extra (R:=16) (K:=Machine.K))
  rw [Store.extend_base] at three
  let endState := z.extend extra
  have all := Connect.link_runs (b:=c) (Machine.low 8) links first three
  have start : Banks.store (Banks.store v.reg b v.heap).reg c (Banks.store v.reg b v.heap).heap = s := by
    change ((u.base (R:=width) (K:=width)).extend u.extra).extend s.extra = s
    rw [Store.extend_base];exact Store.extend_base _
  rw [start] at all
  have len := (windows_length _).trans (events_length I side)
  have len' : (Ray.stream I side).length ≤ I.left.length+I.right.length+4 := by
    apply (Sweep.length_markers ..).trans
    cases side <;> simp [source,west,east,wrap]
  have bound : (windows (events I side)).length+(Ray.stream I side).length ≤
      12*(1+I.left.length+I.right.length) := by omega
  have sz : v.size = s.size := rfl
  have sx : w.size = x.size := rfl
  have sy : (m.base (R:=16) (K:=Machine.K)).size = y.size := rfl
  have le := one.output_size
  have lt := two.output_size
  have sa : a.size = y.size := rfl
  refine ⟨Banks.store a.reg endState.reg endState.heap,all.mono
    (work_bound _ _ _ _ _ (by omega) bound) ?_,?_,?_,?_,?_⟩
  · change max (max _ (max x.size _)) (max a.size _) ≤ _
    omega
  · unfold DSlots
    simp only [heads,List.map_append]
    change Piles s.heap endState.heap (heads (Banks.store a.reg endState.reg endState.heap).reg
      (rightSlots (width+width) selectedSlots) ++ heads (Banks.store a.reg endState.reg endState.heap).reg
      (leftSlots width _))
    rw [heads_right,heads_left]
    apply (selected_piles (s:=endState) (h:=y.heap) (by simp only [endState,Machine.read_low];exact own)).append
    change Piles s.heap y.heap (heads a.reg (rightSlots width candidatesSlots) ++
      heads a.reg (leftSlots width boundsSlots))
    unfold a;rw [heads_right,heads_left];exact stack.append rows.piles
  · rw [DHead,Banks.right_reg];simp only [endState,Machine.read_low];exact rec
  · rw [DRoot,Banks.left_reg];exact (Banks.left_reg ..).trans root'
  rw [DMarkers,Banks.left_reg]
  unfold a
  rw [Banks.right_reg]
  exact candidates_mono out.stream own.inc

end DCH.Unified.Merger.MergerInit

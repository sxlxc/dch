module

public import DCH.Unified.Merger.MergerInit.Sides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

def source (I : Inputs) (d : Bool) := if d then east I else west I

def events (I : Inputs) (d : Bool) :=
  contacts (segments (source I d)) (segments (source I (!d)))

theorem source_pool (I : Inputs) (d : Bool) :
    ∀ p ∈ source I d, p ∈ activePool I.points := by
  intro p m
  apply pool (I:=I) (Finset.Subset.refl _)
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem source_eval (I : Inputs) (t : Params) (d : Bool) :
    (source I d).map (TaggedPoint.eval t) = (evaluated t I).side d := by cases d <;> rfl

def GateSpec (t : Params) (A B : List Point) (es : List Event) :=
  List.Forall₂ (Corresponds t) es (gates A B) ∧
  (gates A B).Pairwise (fun x y => x.point.1 < y.point.1)

theorem events_correct {I : Inputs} (legal : I.Legal) (d : Bool) :
    ∀ᶠ t in levels, let J := evaluated t I
      GateSpec t (J.side d) (J.side (!d)) (events I d) := by
  filter_upwards [supported I.points,tests I.points] with t sup h
  obtain ⟨hs,C,hc⟩ := sup
  let J := evaluated t I
  have inc := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have good := hs.legal (Finset.Subset.refl _) legal
  have eq : J = _ := paint t I C hc
  have ok : J.Legal := by rw [eq];exact C.legal inc good _
  have gp : GeneralPosition ((J.side d).toFinset ∪ (J.side (!d)).toFinset : Finset Point) := by
    have all : GeneralPosition J.points := by rw [eq];exact C.gp inc good _
    cases d
    · exact all
    rw [Finset.union_comm];exact all
  have sep : Disjoint (J.side d).toFinset (J.side (!d)).toFinset := by
    have dis : Disjoint J.left.toFinset J.right.toFinset := by rw [eq];exact C.disjoint inc _
    cases d
    · exact dis
    exact dis.symm
  have no (e) : sideGate (J.side d) (J.side (!d)) e = [] := by
    rw [eq]
    have both := no_sides hs (Finset.Subset.refl _) C e legal
    cases d
    · exact both.1
    exact both.2
  change GateSpec t (J.side d) (J.side (!d)) _
  simp only [GateSpec,gates,no,List.nil_append,List.append_nil]
  have l := ok.side_canonical d
  have r := ok.side_canonical (!d)
  rw [l,r]
  refine ⟨finite_spec gp sep h (source_pool I d) (source_pool I (!d))
    ((source_eval ..).trans l) ((source_eval ..).trans r),List.pairwise_map.mpr ?_⟩
  have strict := finite_strict gp sep
  rw [finiteEvents,List.pairwise_map] at strict
  exact strict

def loadHeads (d : Bool) : Step 16 10 :=
  .seq (.read 9 (if d then 1 else 2) 0) (.read 9 (if d then 2 else 1) 1)

/-- The only input port is the published directory in register 9.
The result is a stack of symbolic gate columns in register 7. -/
def scanGatesRoutine (d : Bool) : Machine.Code :=
  Machine.seq (Machine.lift ((loadHeads d).toRoutine 8)) Machine.finiteSweep

def gateRate := 9*(Machine.rate+3)+18

theorem scanGatesRoutine_from {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {base : Rows 10} (side : Bool) (s : Store (16+Machine.K) 10)
    (legal : I.Legal) (src : Sources d root I loc base)
    (inc : Seed.Contains base s.heap)
    (ptr : s.reg (Machine.low 9) = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, (scanGatesRoutine side).Runs s t (gateRate*n) (s.size+8*n) ∧
      Machine.Stack s.heap t.heap (t.reg (Machine.low 7)) (events I side) ∧
      t.reg (Machine.low 9) = .ptr root ∧
      ∀ᶠ z in levels, let J := evaluated z I
        GateSpec z (J.side side) (J.side (!side)) (events I side) := by
  obtain ⟨h,lk,x,y⟩ := src.cursors inc
  let m : Mem := s.base
  have p : m.reg 9 = .ptr root := ptr
  let u := (m.put 0 (h (if side then 1 else 2))).put 1 (h (if side then 2 else 1))
  have l : m.heap.lookup root = some h := lk
  have start : Machine.Run (Machine.lift ((loadHeads side).toRoutine 8)) m u 3 m.size :=
    Machine.bank (Step.sound _ _ (by simp +decide [loadHeads,Step.exec,Store.put,p,l,u])).1
  have first : Renew.Cursor u.heap (u.reg 0) (source I side) := by
    cases side <;> simp +decide [source,u,Store.put] <;> assumption
  have other : Renew.Cursor u.heap (u.reg 1) (source I (!side)) := by
    cases side <;> simp +decide [source,u,Store.put] <;> assumption
  obtain ⟨v,go,out,save⟩ := Machine.finiteSweep_runs first other
  obtain ⟨e,run⟩ := (start.then go) (s.extra (R:=16) (K:=Machine.K))
  unfold m at run
  rw [Store.extend_base] at run
  have len : (source I side).length + (source I (!side)).length =
      I.left.length+I.right.length+8 := by
    cases side <;> simp [source,west,east,wrap] <;> omega
  have sz : u.size = s.size := rfl
  have sz' : (s.base (R:=16) (K:=Machine.K)).size = s.size := rfl
  refine ⟨v.extend e,run.mono ?_ ?_,?_,?_,events_correct legal side⟩
  · rw [len,gateRate,Nat.add_mul _ 18,Nat.mul_assoc]
    have bound := Nat.mul_le_mul_left (Machine.rate+3) (show I.left.length+I.right.length+8 ≤ 9*(1+I.left.length+I.right.length) by omega)
    rw [Nat.mul_left_comm 9];omega
  · omega
  · rw [Machine.read_low];exact out
  rw [Machine.read_low,save];simp +decide [u,Store.put,p]

theorem scanGatesRoutine_runs {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {base frame : Rows 10} (side : Bool) (s : Store (16+Machine.K) 10)
    (legal : I.Legal) (src : Sources d root I loc base)
    (heap : s.heap = base ∪ frame) (ptr : s.reg (Machine.low 9) = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, (scanGatesRoutine side).Runs s t (gateRate*n) (s.size+8*n) ∧
      Machine.Stack s.heap t.heap (t.reg (Machine.low 7)) (events I side) ∧
      t.reg (Machine.low 9) = .ptr root ∧
      ∀ᶠ z in levels, let J := evaluated z I
        GateSpec z (J.side side) (J.side (!side)) (events I side) := by
  apply scanGatesRoutine_from side s legal src _ ptr
  rw [heap];exact fun _ _ lk => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk

theorem releaseGates_runs {s : Store (16+Machine.K) 10} {f : Rows 10} {es : List Event}
    (out : Machine.Stack f s.heap (s.reg (Machine.low 7)) es) :
    ∃ t, (freeSpine 9 (Machine.low 7) (Machine.low 1) (Machine.low 8)).Runs
      s t (7*es.length+3) s.size ∧ t.heap = f := by
  obtain ⟨g,ads,eq,sep,keys,nd,len,path,_⟩ := out.rows
  obtain ⟨t,go,heap,_⟩ := freeSpine_runs 9 (Machine.low 7) (Machine.low 1) (Machine.low 8)
    (by decide) (by decide) (by decide) eq sep keys nd path
  rw [len] at go
  exact ⟨t,go,heap⟩
end DCH.Unified.Merger.MergerInit

module

public import DCH.Queries.Machine.Interface
import Mathlib.Tactic

/-! Public extreme query on the finite machine. It selects one rotated
chart by sign tests, passes a normalized homogeneous slope, and rotates the
returned original point back into the public output registers. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine IntervalTree

def result (a : Option Point) (k : Frame) : Answer := a.elim .empty fun p => .extreme (k.inverse.apply p)

def readExtreme (k : Frame) (K F : ℕ) : Routine (9+K) F :=
  Routine.seq (port 0) ((Assignment.clear (port 8)).routine F)
    (Routine.branch (.equal (port 0) (port 8)) (setConstant 0 1 K F)
      (Routine.seq (port 0) (chart k.inverse false K F) (setConstant 0 2 K F)))

private theorem saved_put {s : Memory K F} (r : Fin 9) (w : Word) : saved (s.put (port r) w)=saved s := by
  simp only [Store.put,saved,Store.mk.injEq,and_true]
  funext j
  have ne : Fin.natAdd 9 j ≠ port (K:=K) r := fun e => by have := congrArg Fin.val e; simp [port] at this; omega
  simp [Store.extra,Function.update_of_ne ne]

theorem readExtreme_runs (k : Frame) {s : Memory K F} {a : Option Point} (rep : PointReply s a) :
    ∃ u, (readExtreme k K F).Runs s u 17 s.size ∧ saved u=saved s ∧ Output u (result a k) := by
  let z := s.put (port 8) .nil
  have init : ((Assignment.clear (port 8)).routine F).Runs s z 1 s.size := Assignment.runs rfl
  have last : saved z=saved s := saved_put _ _
  have zero : z.reg (port 8)=.nil := by simp [z,Store.put]
  have tag : z.reg (port 0)=s.reg (port 0) := by simp [z,Store.put,port,Function.update]
  cases a with
  | none =>
    have old : s.reg (port 0)=.nil := rep
    have test : (Comparison.equal (port 0) (port 8)).target z=some true := by simp [Comparison.target,tag,old,zero]
    have r := setConstant_runs 0 1 z
    refine ⟨load 0 1 z,?_,(saved_load ..).trans last,output_empty (by simp [load,Store.put])⟩
    exact (Routine.seq_runs (port 0) init (Routine.branch_runs test r)).mono (by decide) (by simp [z,Store.put,Store.size])
  | some p =>
    obtain ⟨old,xy⟩ := rep
    have un : z.reg (port 0)=.scalar 0 := tag.trans old
    have test : (Comparison.equal (port 0) (port 8)).target z=some false := by simp [Comparison.target,un,zero]
    have xy' : Argument z p := by simpa [Argument,Pair,z,Store.put,Store.base,Function.update,port] using xy
    obtain ⟨v,rot,same,coords,_⟩ := chart_runs k.inverse false xy'
    have fin := setConstant_runs 0 2 v
    have size := saved_size same
    refine ⟨load 0 2 v,?_,(saved_load ..).trans (same.trans last),output_extreme (by simp [load,Store.put]) ?_⟩
    · exact (Routine.seq_runs (port 0) init (Routine.branch_runs test (Routine.seq_runs (port 0) rot fin))).mono
        (by decide) (by rw [size]; change max s.size (max s.size (max s.size s.size)) ≤ s.size; simp)
    · simpa [load,Store.put,Argument,Pair,Function.update,port,Store.base,transform] using coords

def oneExtreme (C : Kernel K F) (k : Frame) :=
  Routine.seq (port 0) (chart k true K F) (Routine.seq (port 0) ((normSlope F).bank K)
    (Routine.seq (port 0) (C.vertical k false) (readExtreme k K F)))

theorem oneExtreme_runs {C : Kernel K F} {I S time space} (kernel : VerticalSpec C I S time space)
    {s : Memory K F} {d : Point} (input : Argument s d) (rep : I (saved s)) :
    ∃ u a, (oneExtreme C (up d)).Runs s u (time+42) space ∧ I (saved u) ∧ Output u a ∧ ValidAnswer S (.extreme d) a := by
  let k := up d
  obtain ⟨v,rotate,held,arg,_⟩ := chart_runs k true input
  obtain ⟨w,normalize,hold,fraction⟩ := normalize_runs (a:=-((k.apply d).1)) (b:=(k.apply d).2) arg
  obtain ⟨z,a,search,keep,active,reply⟩ := kernel.query k false w _ (by rwa [hold,held]) fraction
  obtain ⟨u,restore,kept,answer⟩ := readExtreme_runs k reply
  have start := search.input_size
  have stop := search.output_size
  have sizeV := saved_size held
  have sizeW := saved_size hold
  refine ⟨u,result a k,?_,kept ▸ keep,answer,extreme_of_directional d a active⟩
  exact (Routine.seq_runs (port 0) rotate (Routine.seq_runs (port 0) normalize
    (Routine.seq_runs (port 0) search restore))).mono (by omega) (by omega)

/-- A runtime choice of a positive vertical component. The query argument
stays in its original registers through the sign tests. -/
def selectFrame (body : Frame → Routine (9+K) F) : Routine (9+K) F :=
  Routine.seq (port 0) (setConstant 8 0 K F)
    (Routine.branch (.less (port 8) (port 2)) (body .east)
      (Routine.branch (.less (port 2) (port 8)) (body .west)
        (Routine.branch (.less (port 8) (port 1)) (body .north) (body .south))))

theorem selectFrame_runs (body : Frame → Routine (9+K) F) {s u : Memory K F} {d : Point} (xy : Argument s d)
    {k peak} (choice : (body (up d)).Runs (load 8 0 s) u k peak) :
    (selectFrame body).Runs s u (k+5) peak := by
  let z := load 8 0 s
  have x : z.reg (port 1)=.scalar d.1 := by simpa [z,load,Store.put,Function.update,port,Store.base] using xy.1
  have y : z.reg (port 2)=.scalar d.2 := by simpa [z,load,Store.put,Function.update,port,Store.base] using xy.2
  have zero : z.reg (port 8)=.scalar 0 := by simp [z,load,Store.put]
  have pre := setConstant_runs 8 0 s
  have enough : s.size ≤ peak := choice.input_size
  have size : z.size=s.size := rfl
  have also : (load 8 0 s).size=s.size := rfl
  by_cases east : 0<d.2
  · have test : (Comparison.less (port 8) (port 2)).target z=some true := by simp [Comparison.target,zero,y,east]
    rw [show up d=.east by simp [up,east]] at choice
    exact (Routine.seq_runs (port 0) pre (Routine.branch_runs test choice)).mono (by omega) (by omega)
  have eastTest : (Comparison.less (port 8) (port 2)).target z=some false := by simp [Comparison.target,zero,y,east]
  by_cases west : d.2<0
  · have test : (Comparison.less (port 2) (port 8)).target z=some true := by simp [Comparison.target,zero,y,west]
    rw [show up d=.west by simp [up,east,west]] at choice
    exact (Routine.seq_runs (port 0) pre (Routine.branch_runs eastTest (Routine.branch_runs test choice))).mono
      (by omega) (by omega)
  have westTest : (Comparison.less (port 2) (port 8)).target z=some false := by simp [Comparison.target,zero,y,west]
  have test : (Comparison.less (port 8) (port 1)).target z=some (decide (0<d.1)) := by simp [Comparison.target,zero,x]
  have leaf : (if decide (0<d.1) then body .north else body .south).Runs z u k peak := by
    by_cases north : 0<d.1 <;> simpa [up,east,west,north,z] using choice
  exact (Routine.seq_runs (port 0) pre (Routine.branch_runs eastTest (Routine.branch_runs westTest
    (Routine.branch_runs test leaf)))).mono (by omega) (by omega)

def extremeProgram (P : Kernel K F) := selectFrame (oneExtreme P)

theorem extreme_runs {C : Kernel K F} {I S time space} (kernel : VerticalSpec C I S time space)
    {s : Memory K F} {d : Point} (input : Argument s d) (rep : I (saved s)) :
    ∃ u a, (extremeProgram C).Runs s u (time+47) space ∧ I (saved u) ∧ Output u a ∧ ValidAnswer S (.extreme d) a := by
  let z := load 8 0 s
  have xy : Argument z d := by simpa [z,load,Store.put,Store.base,Function.update,port,Argument,Pair] using input
  obtain ⟨u,a,exec,rest⟩ := oneExtreme_runs kernel xy (by rwa [saved_load])
  exact ⟨u,a,selectFrame_runs _ input exec,rest⟩

end DCH.Primal.Physical

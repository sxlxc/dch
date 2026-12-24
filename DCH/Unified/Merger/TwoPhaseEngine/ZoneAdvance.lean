module
public import DCH.Unified.Merger.TwoPhaseEngine.ZoneTest
public import DCH.Unified.Merger.TwoPhaseEngine.Vertical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay SymbolicApply FingerTree24Mut
namespace Zone
variable {s : State} {q : Exact.Query} {v : Loc} {h : Heap}
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {lo hi : Loc} {wall : Bool} {τ : Params} {z : Point}
variable {x : Data} {sd : Bool} {pre post vs : List Loc} {o : Heap} {phi : ℕ}
  {U : Finset Point}

def dispatch (wall : Bool) (inner : Machine) : Machine := .seq (port 27) (classify wall)
  (ifEq (port 14) (high 15) inner
    (saveSign.toRoutine (port 27)))

def advance (wall : Bool) := dispatch wall (boundaryRoutine (Exact.vertical wall))

def Signs (wall : Bool) (q : Exact.Query) (τ : Params) (vs : List Loc) :=
  (∀ a ∈ vs, Exact.XSign wall q τ a) ∧ ∀ a ∈ vs, ∀ b ∈ vs, Exact.SideSign wall q τ a b

def Result (wall : Bool) (s : State) (h : Heap) (vs : List Loc) (phi : ℕ)
    (τ : Params) (z : Point) (lo hi : Loc) (U : Finset Point) :=
  ∃ t k peak, (advance wall).Runs s t k peak ∧ Hardware.Audited (advance wall) s t k peak ∧
    Inversion t z U ∧
    ((Outside lo hi τ z ∧ t.heap = s.heap ∧ (∀ o, Padded s vs phi o → Padded t vs phi o) ∧
      bankRegs t 14 ≠ .nil ∧ k ≤ fee wall + 3 ∧ peak = s.size) ∨
    (¬ Outside lo hi τ z ∧ ∃ v : ColumnRay.Window, ∃ r p, v.all = vs ∧ Exact.Bracket τ v z ∧
      Split t.heap r h ∧ Padded t v.right p r ∧ peak = splitPeak v h ∧
      k + reserve v.right.length p ≤ reserve vs.length phi + fee wall + Exact.roofFee wall +
        C_col_free*(1+v.left.length)+19))

theorem wing_runs (a : Loaded s h q lo hi) (sub : CertRefine.Seed.Contains h s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (left : Exact.XSign wall q τ lo) (right : Exact.XSign wall q τ hi)
    (wing : Outside lo hi τ z) (off : z ∈ upperClosure U)
    (inner : Machine := boundaryRoutine (Exact.vertical wall)) :
    ∃ t k, (dispatch wall inner).Runs s t k s.size ∧
      Hardware.Audited (dispatch wall inner) s t k s.size ∧
      Inversion t z U ∧ t.heap = s.heap ∧
      (∀ vs phi o, Padded s vs phi o → Padded t vs phi o) ∧
      bankRegs t 14 ≠ .nil ∧ k ≤ fee wall + 3 := by
  obtain ⟨u,go,ku,bit⟩ := classify_runs a sub geo left right
  have nil : u.reg (high 15) = .nil := (congrFun ku.bank 15).trans a.zero
  have size : u.size = s.size := congrArg (fun g : Heap => g.keys.card) ku.heap
  have ne : u.reg (port 14) ≠ u.reg (high 15) := by rw [nil];exact bit.mpr wing
  let t := u.put (high 14) ((low u).reg 14)
  have copy : (saveSign.toRoutine (port 27)).Runs u t 1 u.size := (Step.sound _ _ rfl).1
  have branch := ifEq_false (P:=inner) ne copy
  have call := (Routine.seq_runs (port 27) go branch).mono le_rfl (show _ ≤ s.size by simp [size])
  have nz : bankRegs t 14 ≠ .nil := by
    rw [show bankRegs t 14 = (low u).reg 14 from Function.update_self ..];exact bit.mpr wing
  obtain ⟨dom,le⟩ := closure_iff_roof.mp off
  refine ⟨_,_,call,Hardware.audited call,⟨iff_of_false nz le.not_gt,?_⟩,
    ku.heap,?_,nz,by omega⟩
  · intro arr valid
    simpa only [arr.vertical_x] using ((graph_roof (upperChain_increasing U) _).mp
      (arr.vertical_on (upperChain_increasing U) valid dom)).2
  intro vs phi g m
  simp (disch := first | apply Fusion.slots_ne;decide | exact Fusion.separate _ _) only
    [Padded,bankRegs,Fusion.reg_saved,Fusion.reg_low,t,high,Store.put,Function.update_of_ne]
  exact ku.tree m

theorem advance_runs (a : Loaded s h q lo hi)
    (tree : Padded s vs phi o) (sp : Split s.heap o h)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (left : Exact.XSign wall q τ lo) (right : Exact.XSign wall q τ hi)
    (off : Outside lo hi τ z → z ∈ upperClosure U)
    (inside : ¬ Outside lo hi τ z → Exact.Spans vs τ z)
    (live : Direct.Live x h sd) (cut : x.lane sd = pre ++ vs ++ post)
    (chain : (x.lane sd).map (Loc.eval τ) = UpperChain U) (signs : Signs wall q τ vs) :
    Result wall s h vs phi τ z lo hi U := by
  by_cases wing : Outside lo hi τ z
  · obtain ⟨t,k,run,audit,inv,hp,keep,nz,cost⟩ := wing_runs a (included sp.eq sp.sep)
      geo left right wing (off wing)
    exact ⟨_,_,_,run,audit,inv,.inl ⟨wing,hp,keep _ _,nz,cost,rfl⟩⟩
  obtain ⟨u,go,ku,bit⟩ := classify_runs a (included sp.eq sp.sep) geo left right
  have nil : u.reg (high 15) = .nil := (congrFun ku.bank 15).trans a.zero
  have size : u.size = s.size := congrArg (fun g : Heap => g.keys.card) ku.heap
  have eq : u.reg (port 14) = u.reg (high 15) := by
    rw [nil];exact not_ne_iff.mp (mt bit.mp wing)
  obtain ⟨v,ev,base,br,edge⟩ := Exact.covered live cut chain (ku.tree tree)
    (ku.heap.trans sp.eq) sp.sep (inside wing)
  rw [←ev] at signs
  have input : Exact.Input u v wall q phi o h :=
    ⟨base.tree,base.heap,base.sep,Exact.Query.keep a.args ku.bank,a.ready,base.loc,
      br.partition geo signs.1⟩
  obtain ⟨y,l,r,p,w,k,test,hp,dl,df,pair,bill,res⟩ := Exact.vertical_runs input br geo edge
    (signs.2 _ (by simp [ColumnRay.Window.all,ColumnRay.Window.left])
      _ (by simp [ColumnRay.Window.all,ColumnRay.Window.right]))
  obtain ⟨t,free,part,out,inv⟩ := advanceRight_runs pair hp dl df res
  have inner := (Routine.seq_runs (port 27) test free).mono le_rfl (max_le le_rfl test.output_size)
  have branch := ifEq_true (Q:=saveSign.toRoutine (port 27)) eq inner
  have call := (Routine.seq_runs (port 27) go branch).mono le_rfl
    (max_le (size.symm.le.trans inner.input_size) (max_le inner.input_size le_rfl))
  exact ⟨_,_,_,call,Hardware.audited call,inv,.inr ⟨wing,v,r,w,ev,br,part,out,rfl,
    by rw [←ev];omega⟩⟩

end Zone

end DCH.Unified.Merger.TwoPhaseEngine

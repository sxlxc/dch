module
public import DCH.Unified.Merger.ColumnRay.Symbolic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
theorem room : 56 ≤ R_core := by
  have h := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
    SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
  change _ ≤ spare at h
  have : 32 ≤ CertRefine.Color.R := by unfold CertRefine.Color.R;omega
  unfold R_core;omega

def index (i : Fin R) : Fin R_core := ⟨32+i.val,by have := room;have : i.val < 24 := i.isLt;omega⟩
def cell (i : Fin R) := slot (index i)
theorem cells {i j} (ne : i ≠ j) : cell i ≠ cell j :=
  Fusion.slots_ne (by simp [index,Fin.val_inj,ne])
theorem separated (i j) : high i ≠ cell j :=
  Fusion.slots_ne (by change i.val ≠ 32+j.val;omega)

def image (x : ℝ) (s : StoreCol) : Fin R → Word :=
  Function.update (fun i => s.reg (cell i)) rKey (.scalar x)
theorem image_get {i} (h : i ≠ rKey) (x : ℝ) (s : StoreCol) :
    image x s i = s.reg (cell i) := Function.update_of_ne h ..
theorem image_key (x : ℝ) (s : StoreCol) : image x s rKey = .scalar x :=
  Function.update_self ..
theorem image_put {i} (h : i ≠ rKey) (x : ℝ) (s : StoreCol) (w : Word) :
    image x (s.put (cell i) w) = Function.update (image x s) i w := by
  funext j
  by_cases e : j = i
  · subst j;simp [image_get h,Store.put]
  by_cases k : j = rKey
  · subst j;simp [image_key,Ne.symm h]
  simp [image_get k,Store.put,cells e,e]

theorem keep_put (s : StoreCol) (i) (w) : bankRegs (s.put (cell i) w) = bankRegs s := by
  funext j
  exact Function.update_of_ne (separated j i) ..

structure Oracle (wall : Bool) (o f : Rows) (x : ℝ) (q : Query) : Prop where
  sep : o.Disjoint f
  ready : q.ready f
  answer : ∀ i (row : Record) k, o.lookup i = some row → row lowField = .scalar k →
    ∃ v : Loc, row payloadField = .ptr v.addr ∧ TaggedLocator f v ∧ (test wall q v = true ↔ k < x) ∧ k ≠ x

def Sim (p : Step R 10) := ∀ wall : Bool, ∃ (code : Program) (fee : ℕ),
  ∀ {o f x q} {s : StoreCol} {y : Store24}, Oracle wall o f x q → q.loaded s →
    s.heap = o ∪ f → p.exec ⟨image x s,o⟩ = some y →
    ∃ t, code.Runs s t fee s.size ∧ t.heap = s.heap ∧ bankRegs t = bankRegs s ∧
      y = ⟨image x t,o⟩

variable {p a b : Step R 10} {i j : Fin R}

theorem Sim.skip : Sim .skip := by
  intro wall;refine ⟨.skip _ _,0,?_⟩
  intro o f x q s y _ _ _ ex
  exact ⟨_,Routine.skip_runs s,rfl,rfl,(Option.some.inj ex).symm⟩

theorem Sim.clear (h : i ≠ rKey) : Sim (.clear i) := by
  intro wall;refine ⟨(Step.clear (cell i)).toRoutine (port 27),1,?_⟩
  intro o f x q s y _ _ _ ex
  simp [Step.exec] at ex
  exact ⟨s.put (cell i) .nil,(Step.sound _ _ rfl).1,rfl,keep_put s i .nil,by rw [image_put h,←ex];rfl⟩

theorem Sim.copy (h : i ≠ rKey) (g : j ≠ rKey) : Sim (.copy i j) := by
  intro wall;refine ⟨(Step.copy (cell i) (cell j)).toRoutine (port 27),1,?_⟩
  intro o f x q s y _ _ _ ex
  simp [Step.exec,image_get h] at ex
  exact ⟨s.put (cell j) (s.reg (cell i)),(Step.sound _ _ rfl).1,rfl,keep_put s j (s.reg (cell i)),by rw [image_put g,←ex];rfl⟩

theorem Sim.read {d} (h : i ≠ rKey) (g : j ≠ rKey) : Sim (.read i d j) := by
  intro wall;refine ⟨(Step.read (cell i) d (cell j)).toRoutine (port 27),1,?_⟩
  intro o f x q s y _ _ heap ex
  cases e : s.reg (cell i) <;> simp [Step.exec,image_get h,e] at ex
  rename_i n
  cases lk : o.lookup n <;> simp [lk] at ex
  rename_i row
  have rd : s.heap.lookup n = some row := by rw [heap];exact lookup_union_owned lk
  exact ⟨_,(Step.sound _ _ (Step.exec_read _ _ _ e rd)).1,rfl,keep_put s j (row d),
    by rw [image_put g,←ex];rfl⟩

end DCH.Unified.Merger.ColumnRay.Exact

module

public import DCH.Parametric.PageKeyMachine
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! Compile the historical-key sign predicate against the six-field
resident ABI directly. The machine only reads the two raw cutoffs and
its result is the same exact SOS ordering used by the record model. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCompare
open PointerMachine Arena Perturb Perturb.Sparse.Physical.Template Workspace
open RecordKeys.Physical Merger.Physical.BridgeCode
open PageKeyMachine (Width CutAt)
open scoped Classical

def widen {A F K} : Binding A F→Binding A (F+K)
  | .arg i => .arg i
  | .const r => .const r
  | .field b j => .field (widen b) (Fin.castAdd K j)

theorem value {A} (p : Binding A 4) (args : Fin A→Word) (h : HeapFrame.Rows 6) :
    (widen (K:=2) p).value args h=p.value args (Arena.project h) := by
  induction p with
  | arg | const => rfl
  | field b j ih =>
    simp only [widen,Binding.value,ih]
    cases v : b.value args (Arena.project h) with
    | none => rfl
    | some w =>
      cases w with
      | nil | scalar => rfl
      | ptr i =>
        change (h.lookup i).bind (fun r => some (r (Fin.castAdd 2 j)))=((Arena.project h).lookup i).bind (fun r => some (r j))
        rw [Arena.project_lookup];cases h.lookup i <;> rfl

def tags := fun i => widen (K:=2) (PageKeyMachine.tags i)
def paths := fun i => widen (K:=2) (PageKeyMachine.paths i)
def cmp := Entry.routine tags (fun _=>paths)
def clock := Entry.clock tags (fun _=>paths)

theorem runs (s : Entry.Mem 2 6) (a b : Cut) (fb : Row) (tag : Point→ℕ)
    (fallback : fb.Valid tag) (va : ∀r∈a.origin,r.Valid tag) (vb : ∀r∈b.origin,r.Valid tag) {i j}
    (l : CutAt (Arena.project s.heap) fb i a) (r : CutAt (Arena.project s.heap) fb j b)
    (left : external s 0=.ptr i) (right : external s 1=.ptr j) :
    ∃ t,cmp.Runs s t clock s.size ∧ t.heap=s.heap ∧ external t=external s ∧
      t.reg (Entry.work 2 1)=.scalar (Perturb.Sparse.Physical.encode (test a b).ret) := by
  let source : PageKeyMachine.Native := ⟨s.reg,Arena.project s.heap⟩
  obtain ⟨mode,arguments⟩ := PageKeyMachine.ready source a b fb l r left right
  obtain ⟨t,run,heap,ext,val⟩ := Entry.comparator tags (fun _=>paths) a b fb tag fallback va vb s
    (fun i => (value _ _ _).trans (mode i)) (fun j => (value _ _ _).trans (arguments j))
  exact ⟨t,run,heap,ext,(evaluate_cost a b).1 ▸ val⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCompare

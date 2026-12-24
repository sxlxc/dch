module
public import DCH.Unified.Merger.Splitter.ClosedCode
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

abbrev Bits := Bool × Bool
def marked (s : Mem) (b : Bits) := (s.put 2 (bitWord b.1)).put 3 (bitWord b.2)

def Reads (oracle : Program) (cost : ℕ) (heap : Rows) (red blue w : Word) (b : Bits) :=
  ∀ s : Mem, s.heap = heap → s.reg 4 = red → s.reg 5 = blue → s.reg 1 = w →
    Run oracle s (marked s b) cost s.size

/-- The frame is read-only. Payloads may have moved to new leaf addresses. -/
def Oracle (oracle : Program) (cost : ℕ) (f : Rows) (red blue : Word)
    (xs : List Item) (c : ProtectedColoring xs.length) :=
  ∀ (i : Fin xs.length) (s : Color.State) (a : ℕ),
    Scan.Extends f s.heap → s.reg (Color.port 4) = red → s.reg (Color.port 5) = blue →
    s.reg (Color.port 1) = .ptr a → Points s.heap (.ptr a) xs[i].payload →
    ∃ t, oracle.Runs s t cost s.size ∧ t.heap = s.heap ∧
      t.reg (Color.port 2) = bitWord (c.inspect (i.val+1)).1 ∧
      t.reg (Color.port 3) = bitWord (c.inspect (i.val+1)).2 ∧
      ∀ j : Fin 32, j ≠ 2 → j ≠ 3 → t.reg (Color.port j) = s.reg (Color.port j)

variable {oracle : Program} {cost : ℕ} {red blue : Word} {f h : Rows}
  {xs : List Item} {c : ProtectedColoring xs.length}

theorem Oracle.read (o : Oracle oracle cost f red blue xs c) (ext : Scan.Extends f h)
    {a i : ℕ} (lo : 0 < i) (hi : i ≤ xs.length)
    (pt : Points h (.ptr a) (xs[i-1]'(by omega)).payload) :
    Reads oracle cost h red blue (.ptr a) (c.inspect i) := by
  intro s heap r b p e
  obtain ⟨t,run,ht,tr,tb,rest⟩ := o ⟨i-1,by omega⟩ (s.extend e) a
    (by change Scan.Extends f s.heap;rw [heap];exact ext) (by simp [r]) (by simp [b])
    (by simp [p]) (by change Points s.heap _ _;rw [heap];exact pt)
  simp only [Nat.sub_add_cancel lo] at tr tb
  have eq : base t = marked s (c.inspect i) := by
    simp only [base,Store.base,marked,Store.put,Store.mk.injEq]
    refine ⟨?_,ht⟩
    funext j
    change t.reg (Color.port j) = _
    by_cases a : j = 2
    · subst j;simp +decide [tr]
    by_cases d : j = 3
    · subst j;simp [tb]
    simp [rest j a d,a,d]
  refine ⟨t.extra (R:=32),?_⟩
  rw [←eq,base,Store.extend_base]
  exact run

def sentinel (right : Bool) : Bits := (!right,right)
def inspectCode (oracle : Program) (right : Bool) : Program :=
  branch 1 27 (liftCode ((Step.seq (R:=32) (F:=10)
    (if right then .clear 2 else .const 1 2) (if right then .const 1 3 else .clear 3)).toRoutine 27)) oracle

def Inspect (oracle : Program) (cost : ℕ) (h : Rows) (red blue : Word)
    (right : Bool) (w : Word) (b : Bits) :=
  (w = .nil ∧ b = sentinel right) ∨ (w ≠ .nil ∧ Reads oracle cost h red blue w b)

theorem inspect_runs {s : Mem} {w : Word} {b : Bits} {right : Bool}
    (x : Inspect oracle cost h red blue right w b) (heap : s.heap = h)
    (r : s.reg 4 = red) (l : s.reg 5 = blue) (p : s.reg 1 = w) (z : s.reg 27 = .nil) :
    Run (inspectCode oracle right) s (marked s b) (cost+4) s.size := by
  unfold inspectCode
  rcases x with ⟨rfl,rfl⟩|⟨ne,rd⟩
  · have ex : (Step.seq (R:=32) (F:=10) (if right then .clear 2 else .const 1 2)
        (if right then .const 1 3 else .clear 3)).exec s = some (marked s (sentinel right)) := by
      cases right <;> rfl
    refine (Run.yes (q:=oracle) (p.trans z.symm) (lifted (Step.sound _ 27 ex).1)).mono ?_ ?_
    · cases right <;> simp [Step.cost]
    · cases right <;> simp [Step.allocs]
  · exact (Run.no (i:=1) (j:=27) (by rw [p,z];exact ne) (rd s heap r l p)).mono
      (by omega) (by simp)

theorem frameExt {g : Rows} (disj : g.Disjoint f) : Scan.Extends f (g ∪ f) := by
  intro i r l
  rw [Finmap.lookup_union_right (fun m => disj i m (Finmap.mem_of_lookup_eq_some l))]
  exact l

theorem Oracle.inspect {s : Mem} {p : ℕ} {g : Rows} (o : Oracle oracle cost f red blue xs c)
    (a : OpenTreeRep s xs p g f) {i : ℕ} (hi : i ≤ xs.length) :
    Inspect oracle cost s.heap red blue false (ptr xs i) (c.inspect i) ∧
    Inspect oracle cost s.heap red blue true (ptr xs (i+1)) (c.inspect (i+1)) := by
  have real (j : ℕ) (l : 0 < j) (u : j ≤ xs.length) (side : Bool) :
      Inspect oracle cost s.heap red blue side (ptr xs j) (c.inspect j) := by
    rw [ptr_item l u]
    obtain ⟨row,lk,_,pay⟩ := a.lookup (List.getElem_mem (by omega : j-1 < xs.length))
    exact .inr ⟨by simp,o.read (by rw [a.heap];exact frameExt a.disj) l u ⟨row,lk,pay⟩⟩
  constructor
  · by_cases z : i = 0
    · subst i;exact .inl ⟨rfl,by simp [ProtectedColoring.inspect,sentinel]⟩
    exact real _ (by omega) hi _
  · by_cases e : i = xs.length
    · subst i
      have := c.redEnd.isLt
      have := c.beforeBlue.isLt
      exact .inl ⟨ptr_past _,by simp [ProtectedColoring.inspect,sentinel];omega⟩
    exact real _ (by omega) (by omega) _

end DCH.Unified.Merger.Splitter.ClosedTree

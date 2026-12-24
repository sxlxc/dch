module

public import DCH.Parametric.BaseQueryMachine
public import DCH.Parametric.OptimalHull
import Mathlib.Tactic

/-! Physical query indexes for the arbitrary-time bootstrap. The contact
controller may visit a different child depending on the answer from a
resident, even when the resident query has no feasible parameter. Its
interface records the exact modeled answer and its particular clock. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine IntervalTree Parametric Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic
open RecordKeys.VerticalPathMachine (rootPath Kept nodeId)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open VerticalFold (SmallReply smallPort)
open scoped Classical

structure Index {H : Type} {D : ℕ → ℕ} (hp : Parametric.Heap H D) where
  kv : ℕ
  kc : ℕ
  vertical : Routine (3+kv) 4
  contact : Routine (3+kc) 4
  price : ℕ
  positive : 0 < hp.factor
  At : HeapFrame.Rows 4 → Word → H → Finset Point → Prop
  mono : ∀ {h k root a B}, At h root a B → Kept h k → At k root a B
  vertical_runs : ∀ {a B n} (s : Store (3+kv) 4) (q : Ratio),
    hp.rep a B n → At s.heap (s.reg (smallPort kv 0)) a B →
    s.reg (smallPort kv 1)=.scalar q.num → s.reg (smallPort kv 2)=.scalar q.den →
    ∃ u ans, vertical.Runs s u (price*logBudget n) (s.size+price*logBudget n) ∧
      u.heap=s.heap ∧ SmallReply u ans ∧ DirectionalAnswer B q.value ans
  contact_runs : ∀ {a B n} (s : Store (3+kc) 4) (q : Point),
    hp.rep a B n → At s.heap (s.reg (smallPort kc 0)) a B →
    s.reg (smallPort kc 1)=.scalar q.1 → s.reg (smallPort kc 2)=.scalar q.2 →
    ∃ u, contact.Runs s u (price*((hp.contact a q).time+1)) s.size ∧
      u.heap=s.heap ∧ SmallReply u (hp.contact a q).ret

/-- A live node's first field is used by the routing directory. The second
field stores the root word of its secondary, including a null root for an
empty directory. -/
def Directory (addr : ℕ → ℕ) (h : HeapFrame.Rows 4) (root : Word) : RecordKeys.Root → Prop
  | .empty => root=.nil
  | .live k t => root=.ptr (addr (nodeId k t)) ∧ RecordKeys.VerticalPathMachine.Rep addr h k t

private theorem rep_mono {addr h h'} (keep : Kept h h') (k : ℕ) (t : RecordKeys.Tree k)
    (rep : RecordKeys.VerticalPathMachine.Rep addr h k t) :
    RecordKeys.VerticalPathMachine.Rep addr h' k t := by
  induction k with
  | zero =>
    obtain ⟨hdr,rd,leaf⟩ := rep
    exact ⟨hdr,keep _ _ rd,leaf⟩
  | succ k ih =>
    obtain ⟨hdr,p,rd,ptr,page,next⟩ := rep
    exact ⟨hdr,p,keep _ _ rd,ptr,page.mono keep,fun x => ih _ (next x)⟩

theorem Directory.mono {addr h h' root rt} (v : Directory addr h root rt) (keep : Kept h h') :
    Directory addr h' root rt := by
  cases rt with
  | empty => exact v
  | live k t => exact ⟨v.1,rep_mono keep k t v.2⟩

theorem Directory.atRoot {addr rt} (s : RecordKeys.VerticalPathMachine.Mem)
    (v : Directory addr s.heap (s.reg 0) rt) :
    RecordKeys.VerticalPathMachine.RootRep addr s rt := by cases rt <;> exact v

variable {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}

def visits (hp : Parametric.Heap H D) (e : IntervalTree.Sentinels.Symbolic.Mutable H)
    (rt : RecordKeys.Root) (i : ℕ) :=
  (∃ x, i ∈ rootPath x rt) ∨
  (∃ p, i ∈ ContactQueryMachine.rootVisits (fun j => hp.contact (e.db.heaps j).heap p) p rt)

/-- Each reachable node has a header and a recursively represented secondary.
The address map and the resident sets are proof witnesses only. -/
def Layer (X : Index hp) (j : ℕ) (e : IntervalTree.Sentinels.Symbolic.Mutable H) (tag : Point → ℕ)
    (h : HeapFrame.Rows 4) (root : Word) :=
  let rt := RecordKeys.Root.named tag e.tree.root
  ∃ (addr : ℕ → ℕ) (resident : ℕ → Finset Point),
    Directory addr h root rt ∧ ∀ i, visits hp e rt i →
      ∃ n ≤ j^4, hp.rep (e.db.heaps i).heap (resident (addr i)) n ∧
        ∃ hdr, h.lookup (addr i)=some hdr ∧ X.At h (hdr 1) (e.db.heaps i).heap (resident (addr i))

theorem Layer.mono {X : Index hp} {j e tag h root h'} (v : Layer X j e tag h root)
    (keep : Kept h h') : Layer X j e tag h' root := by
  obtain ⟨addr,res,dir,nodes⟩ := v
  refine ⟨addr,res,dir.mono keep,?_⟩
  intro i hi
  obtain ⟨n,cap,valid,hdr,read,ok⟩ := nodes i hi
  exact ⟨n,cap,valid,hdr,keep _ _ read,X.mono ok keep⟩

open Merger.Physical.BridgeCode (Script Atom)

/-- Dereference an outer node's secondary link before entering its query. -/
def follow {K : ℕ} (P : Routine (3+K) 4) : Routine (3+K) 4 :=
  let r := smallPort K 0
  .seq r ((Merger.Physical.BridgeCode.load (F:=4) r 1 r).code r) P

theorem follow_runs {K : ℕ} {P : Routine (3+K) 4} {s u : Store (3+K) 4} {i hdr time space}
    (ptr : s.reg (smallPort K 0)=.ptr i) (read : s.heap.lookup i=some hdr)
    (go : P.Runs (s.put (smallPort K 0) (hdr 1)) u time (s.size+space)) :
    (follow P).Runs s u (time+2) (s.size+space) := by
  let r := smallPort K 0
  have entry : (Merger.Physical.BridgeCode.load (F:=4) r 1 r).exec s=some (s.put r (hdr 1)) := by
    simp [Merger.Physical.BridgeCode.load,Script.exec,Atom.exec,r,ptr,read]
  have run := Routine.seq_runs r ((Merger.Physical.BridgeCode.load (F:=4) r 1 r).sound r entry).1 go
  exact run.mono (by change 1+1+time ≤ _; omega) (by omega)

end DCH.Primal.Physical.ChartIndex

module

public import DCH.FingerTree.ReadProgram
public import DCH.FingerTree.Locate
import Mathlib.Tactic

/-! A fixed pointer-machine finger-search program. Its three ascending fingers
try their immediate horizontal neighbors. On the first hit it descends to
the target leaf using at most three separator comparisons at each level. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.SearchMachine
open PointerMachine ReadCode Block
abbrev Stage := Fin 6
abbrev Code := Block 10 9 Stage
abbrev Reg := Registers 10
abbrev Mem := Heap 9

/-- Fields zero through six follow the write kernels. Fields seven and eight
contain the low and high scalar comparison keys. -/
def optional {ι : Type*} (addr : ι → ℕ) (p : Option ι) : Word := (p.map (Word.ptr ∘ addr)).getD .nil

def record {ι : Type*} (t : Links ι ℝ) (addr : ι → ℕ) (u : ι) (j : Fin 9) : Word :=
  match j.val with
  | 0 => optional addr (t.prev u)
  | 1 => optional addr (t.next u)
  | 2 => .ptr (addr (t.parent u))
  | 7 => .scalar (t.low u)
  | 8 => .scalar (t.high u)
  | k => optional addr ((t.children u).bind (fun cs => cs.list[k-3]?))

def Stored {ι : Type*} (t : Links ι ℝ) (addr : ι → ℕ) (mem : Mem) :=
  ∀ u, mem.lookup (addr u) = some (record t addr u)

def takeNode (src : Fin 10) : Code := .copy src 3 (.jump 4)

def near (src : Fin 10) (miss : Stage) : Code :=
  let failed : Code := .jump miss
  let left : Code := .read src 0 7 (.equal 7 5 failed
    (.read 7 7 6 (.less 4 6 failed (takeNode 7))))
  let right : Code := .read src 1 7 (.equal 7 5 failed
    (.read 7 8 6 (.less 6 4 failed (takeNode 7))))
  .read src 7 6 (.less 4 6 left (.read src 8 6 (.less 6 4 right (takeNode src))))

def ascend : Code := .read 0 2 0 (.read 1 2 1 (.read 2 2 2 (.jump 0)))

def descend : Code :=
  let third : Code := .read 3 6 8 (.equal 8 5 (takeNode 7)
    (.read 7 8 6 (.less 6 4 (takeNode 8) (takeNode 7))))
  let second : Code := .read 3 5 7 (.equal 7 5 (takeNode 8)
    (.read 8 8 6 (.less 6 4 third (takeNode 8))))
  let first : Code := .read 3 4 8 (.read 7 8 6 (.less 6 4 second (takeNode 7)))
  .read 3 3 7 (.equal 7 5 (.jump 5) first)

/-- Stages 0–2 inspect the arbitrary, left, and right finger. Stage 3 moves
all three upward. Stage 4 descends. Stage 5 returns the leaf in register 3. -/
def blocks (b : Stage) : Code :=
  match b.val with | 0 => near 0 1 | 1 => near 1 2 | 2 => near 2 3 | 3 => ascend | 4 => descend | _ => .halt

abbrev machine := ReadCode.machine blocks 0

def state (b : Stage) (reg : Reg) (mem : Mem) : machine.State :=
  atLabel blocks 0 (entry blocks b) reg mem

/-- Only the three ascending pointers, the scalar target and the null
register are carried across search rounds. -/
structure Stable (r s : Reg) : Prop where
  same : ∀ i : Fin 10, i < 6 → i ≠ 3 → s i = r i

theorem Stable.refl (r : Reg) : Stable r r := ⟨fun _ _ _ => rfl⟩
theorem Stable.trans {r s t : Reg} (a : Stable r s) (b : Stable s t) : Stable r t :=
  ⟨fun i h hn => (b.same i h hn).trans (a.same i h hn)⟩

theorem Stable.scratch {r s : Reg} (h : Stable r s) (j : Fin 10) (v : Word)
    (unused : 6 ≤ j ∨ j = 3) : Stable r (Function.update s j v) := by
  refine ⟨fun i hi h3 => ?_⟩
  have hn : i ≠ j := by rcases unused with hj|rfl <;> omega
  rw [Function.update_of_ne hn]
  exact h.same i hi h3

structure Args (r : Reg) (key : ℝ) : Prop where
  query : r 4 = .scalar key
  null : r 5 = .nil

theorem Args.stable {r s : Reg} {key : ℝ} (a : Args r key) (h : Stable r s) : Args s key :=
  ⟨(h.same 4 (by decide) (by decide)).trans a.query,(h.same 5 (by decide) (by decide)).trans a.null⟩

section Probes
variable {ι : Type*} (t : Links ι ℝ) (addr : ι → ℕ) (mem : Mem) (heap : Stored t addr mem)

set_option maxHeartbeats 1200000 in
include heap in
theorem near_eval (u : ι) (src : Fin 10) (slot : src < 3) (miss : Stage) (reg : Reg) (key : ℝ)
    (args : Args reg key) (ptr : reg src = .ptr (addr u)) :
    ∃ fin, Stable reg fin ∧ match t.nearby u key with
      | some v => (near src miss).eval mem reg = some (4,fin) ∧ fin 3 = .ptr (addr v)
      | none => (near src miss).eval mem reg = some (miss,fin) := by
  have s6 : src ≠ 6 := by omega
  have lookup (v : ι) := heap v
  by_cases lo : key < t.low u <;> by_cases hi : t.high u < key
  all_goals try (guard_hyp lo : key < t.low u; cases hp : t.prev u)
  all_goals try (guard_hyp lo : ¬ key < t.low u; guard_hyp hi : t.high u < key; cases hp : t.next u)
  all_goals try (rename_i v; guard_hyp hp : t.prev u = some v; by_cases edge : key < t.low v)
  all_goals try (rename_i v; guard_hyp hp : t.next u = some v; by_cases edge : t.high v < key)
  all_goals simp [Links.nearby,near,eval,takeNode,record,optional,Function.update,args.query,args.null, *]

  all_goals repeat apply Stable.scratch _ _ _ (by decide)
  all_goals exact Stable.refl _

include heap in
set_option maxHeartbeats 1300000 in
theorem descend_eval (u : ι) (reg : Reg) (key : ℝ)
    (args : Args reg key) (ptr : reg 3 = .ptr (addr u)) :
    ∃ fin, Args fin key ∧ match t.children u with
      | none => descend.eval mem reg = some (5,fin) ∧ fin 3 = .ptr (addr u)
      | some cs => descend.eval mem reg = some (4,fin) ∧ fin 3 = .ptr (addr (t.choose key cs)) := by
  have lookup (v : ι) := heap v
  cases hc : t.children u with
  | none =>
    simp [descend,eval,ptr,lookup,record,hc,optional,args.null]
    exact args.stable ((Stable.refl reg).scratch _ _ (by decide))
  | some cs =>
    cases cs with
    | two a b =>
      by_cases ca : t.high a < key <;>
        simp [descend,eval,takeNode,ptr,lookup,record,hc,optional,Children.list,args.null,args.query,Links.choose,ca]
      all_goals apply args.stable
      all_goals repeat apply Stable.scratch _ _ _ (by decide)
      all_goals exact Stable.refl _
    | three a b c =>
      by_cases ca : t.high a < key <;> by_cases cb : t.high b < key <;>
        simp [descend,eval,takeNode,ptr,lookup,record,hc,optional,Children.list,args.null,args.query,Links.choose,ca,cb]
      all_goals apply args.stable
      all_goals repeat apply Stable.scratch _ _ _ (by decide)
      all_goals exact Stable.refl _
    | four a b c d =>
      by_cases ca : t.high a < key <;> by_cases cb : t.high b < key <;> by_cases cc : t.high c < key <;>
        simp [descend,eval,takeNode,ptr,lookup,record,hc,optional,Children.list,args.null,args.query,Links.choose,ca,cb,cc]
      all_goals apply args.stable
      all_goals repeat apply Stable.scratch _ _ _ (by decide)
      all_goals exact Stable.refl _

structure FingersAt (addr : ι → ℕ) (r : Reg) (f : Links.Fingers ι) : Prop where
  origin : r 0 = .ptr (addr f.finger)
  left : r 1 = .ptr (addr f.left)
  right : r 2 = .ptr (addr f.right)

theorem FingersAt.stable {r s : Reg} {f : Links.Fingers ι} (a : FingersAt addr r f) (h : Stable r s) :
    FingersAt addr s f := ⟨(h.same 0 (by decide) (by decide)).trans a.origin,
      (h.same 1 (by decide) (by decide)).trans a.left,(h.same 2 (by decide) (by decide)).trans a.right⟩

include heap in
theorem ascend_eval (f : Links.Fingers ι) (reg : Reg) (key : ℝ) (args : Args reg key)
    (fingers : FingersAt addr reg f) :
    ∃ fin, ascend.eval mem reg = some (0,fin) ∧ Args fin key ∧ FingersAt addr fin (t.parents f) := by
  have lookup (v : ι) := heap v
  simp [ascend,eval,fingers.origin,fingers.left,fingers.right,lookup,record]
  constructor
  · exact ⟨by simpa using args.query,by simpa using args.null⟩
  · exact ⟨by simp [Links.parents],by simp [Links.parents],by simp [Links.parents]⟩

end Probes
end DCH.FingerTree.SearchMachine

module
public import DCH.Unified.Merger.TieBookWrapper.Interface
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

/-- A destructor consumes just the component rooted at port zero. -/
structure Destructor (n : ℕ) where
  owns : Word → Heap → Prop
  code : Routine (n+1) 10
  rate : ℕ
  sound : ∀ (s : Store (n+1) 10) {h f : Heap}, owns (s.reg 0) h →
    s.heap = h ∪ f → h.Disjoint f →
    ∃ t, code.Runs s t (rate * (1 + h.keys.card)) s.size ∧ t.heap = f

/-- During the child calls the last register protects the parent address. -/
structure Fields (n : ℕ) where
  owns : Row → Heap → Prop
  code : Routine (n+2) 10
  rate : ℕ
  sound : ∀ (s : Store (n+2) 10) {h f : Heap} {i : ℕ} {r : Row}, owns r h →
    s.heap = h ∪ f → h.Disjoint f → s.reg (Fin.last (n+1)) = .ptr i →
    f.lookup i = some r →
    ∃ t, code.Runs s t (rate * (1 + h.keys.card)) s.size ∧ t.heap = f ∧
      t.reg (Fin.last (n+1)) = .ptr i

variable {n : ℕ}

def Fields.empty : Fields n where
  owns _ h := h = ∅
  code := .skip _ _
  rate := 0
  sound := by
    intro s a f i r h eq _ cur _
    subst_vars
    exact ⟨s,(Routine.skip_runs s).mono (by simp) le_rfl,by simpa using eq,cur⟩

theorem joinCost (a b x y : ℕ) :
    a*(1+x)+1+b*(1+y) ≤ (a+1+b)*(1+(x+y)) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

def Fields.child (j : Fin 10) (d : Destructor n) (rest : Fields n) : Fields n where
  owns r h := ∃ a b : Heap, h = a ∪ b ∧ a.Disjoint b ∧ d.owns (r j) a ∧ rest.owns r b
  code := .seq 0 (.seq 0 (rRead (Fin.last (n+1)) j 0) (d.code.bank 1)) rest.code
  rate := d.rate + 2 + 1 + rest.rate
  sound := by
    intro s h f i r part eq sep cur lk
    obtain ⟨a,b,rfl,ab,first,tail⟩ := part
    obtain ⟨af,bf⟩ := rows_disjoint_union_left.mp sep
    rw [Finmap.union_assoc] at eq
    have dis := rows_disjoint_union_right.mpr ⟨ab,af⟩
    have read := rRead_runs s _ j 0 cur (show s.heap.lookup i = some r by rw [eq]; exact rightRead dis (rightRead bf lk))
    obtain ⟨v,go,hv⟩ := d.sound ((s.put 0 (r j)).base (K:=1))
      (by change d.owns ((s.put 0 (r j)).reg 0) a; simpa [Store.put] using first) eq dis
    let y := s.put 0 (r j : Word)
    let z := v.extend (y.extra (K:=1))
    have run := d.code.bank_runs (y.extra (K:=1)) go
    rw [Store.extend_base] at run
    have keep : z.reg (Fin.last (n+1)) = .ptr i := by
      change z.reg (Fin.natAdd (n+1) (0 : Fin 1)) = _
      have ne : Fin.natAdd (n+1) (0 : Fin 1) ≠ 0 := by
        intro e
        have := congrArg Fin.val e
        simp at this
      simp only [z,Store.extend,Fin.addCases_right,Store.extra,y,Store.put,Function.update_of_ne ne]
      exact cur
    obtain ⟨t,done_,ht,save⟩ := rest.sound z tail hv bf keep lk
    have one := Routine.seq_runs 0 read run
    have sz : z.size ≤ s.size := by
      have aux : z.size ≤ max s.size s.size := one.output_size
      omega
    refine ⟨t,(Routine.seq_runs 0 one done_).mono ?_ ?_,ht,save⟩
    · rw [rows_union_card ab]
      apply le_trans _ (joinCost (d.rate+2) rest.rate _ _)
      rw [Nat.add_mul]
      omega
    change max (max s.size s.size) z.size ≤ _
    omega

end DCH.Unified.Merger.DisjointCore

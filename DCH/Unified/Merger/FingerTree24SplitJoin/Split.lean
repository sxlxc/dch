module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Subtree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- Save the pivot across boundary extraction. A root needs only the inner
split. Otherwise the extreme piece is split and the outside tree is
reattached by one join. Neither case scans the shorter output. -/
def splitAtLogRoutine : Code :=
  Routine.seq gReg ((Step.copy srcItem 25).toRoutine gReg)
    (Routine.seq gReg (boundaryExtract.bank 4) finishExtract)

abbrev splitAtRoutine := splitAtLogRoutine

def C_sp : ℕ := 2
def C_split := extractCostBase + subtreeCost + 3

theorem splitAtLogRoutine_runs {s : Mem} {pre suf : List Item} {m : Item} {a f : Rows} {p phi : ℕ}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg srcRoot = .ptr p) (hp : s.reg srcItem = .ptr m.addr) :
    ∃ t l r q z k,
      splitAtLogRoutine.Runs s t k (f.keys.card + 2 * (pre.length + (m :: suf).length) + C_sp) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧
      Model (t.reg srcRoot) pre q l ∧ Model (t.reg accRoot) (m :: suf) z r ∧
      k + C_pot_split * (q + z) ≤ C_pot_split * phi +
        C_split * (1 + Nat.log 2 (min pre.length (m :: suf).length + 1)) ∧
      t.size ≤ f.keys.card + 2 * (pre.length + (m :: suf).length) := by
  let u := s.put 25 (s.reg srcItem)
  have init : (Step.copy srcItem 25).exec s = some u := rfl
  obtain ⟨v,q,w,h,branch,run,ex,mem,le,cost⟩ :=
    boundaryExtract_runs (s := u.base) hm hh hd hr hp
  obtain ⟨y,bank,hy,gy,save⟩ := bankRun run
  have eq : y.base = v := congrArg₂ Store.mk (funext gy) hy
  rw [← eq] at ex
  have size : s.size ≤ f.keys.card + 2*(pre.length + (m :: suf).length) := by
    have card := hm.card_le
    rw [List.length_append] at card
    rw [Store.size,hh,rows_union_card hd]; omega
  have pivot : y.reg 25 = .ptr m.addr := (save 25 (by decide)).trans hp
  obtain ⟨t,z,k,tail,d,work⟩ := finishExtract_runs hm ex mem pivot (bank.output_size.trans size)
  have full := Routine.seq_runs gReg ((Step.copy srcItem 25).sound gReg init).1
    (Routine.seq_runs gReg bank tail)
  have bound := d.card_le
  obtain ⟨l,r,i,j,ht,dl,df,ml,mr,rfl⟩ := d.trees
  refine ⟨t,l,r,i,j,_,full.mono le_rfl ?_,ht,dl,df,ml,mr,?_,bound⟩
  · change max (s.size + 0) (max s.size _) ≤ _
    unfold C_sp; omega
  · have lim : h ≤ Nat.log 2 (min pre.length (m :: suf).length + 1) :=
      le.trans (Nat.log_mono_right (by simp))
    have pay := Nat.mul_le_mul_left subtreeCost (Nat.add_le_add_left lim 1)
    rw [C_split,Nat.add_mul,Nat.add_mul,Nat.mul_add 3]
    change 1 + 1 + (w + 1 + k) + _ ≤ _
    omega

/-- The endpoint-based interface remains available to existing callers. -/
theorem splitAtRoutine_runs {s : Mem} {pre suf : List Item} {m : Item} {a f : Rows} {p phi : ℕ}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg srcRoot = .ptr p) (hp : s.reg srcItem = .ptr m.addr)
    (_gx : s.reg accRoot = endWord false (pre ++ m :: suf))
    (_gy : s.reg accItem = endWord true (pre ++ m :: suf)) :
    ∃ t l r q z k,
      splitAtRoutine.Runs s t k (f.keys.card + 2 * (pre.length + (m :: suf).length) + C_sp) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧
      Model (t.reg srcRoot) pre q l ∧ Model (t.reg accRoot) (m :: suf) z r ∧
      k + C_pot_split * (q + z) ≤ C_pot_split * phi +
        C_split * (1 + Nat.log 2 (min pre.length (m :: suf).length + 1)) ∧
      t.size ≤ f.keys.card + 2 * (pre.length + (m :: suf).length) := by
  exact splitAtLogRoutine_runs hm hh hd hr hp

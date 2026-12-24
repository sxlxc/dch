module
public import DCH.Unified.Merger.SplitterFast.Jump
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


variable {s : Mem} {xs : List Item} {a f : Rows} {p m cost : ℕ}
  {c : ProtectedColoring xs.length} {o : Program} {v : Regs}

def Executes (s : Mem) (xs : List Item) (a f : Rows) (p : ℕ)
    (c : ProtectedColoring xs.length) (o : Program) (cost m : ℕ) (q : Program) (w : ℕ) :=
  ∃ t, Run q s t w s.size ∧ World t xs a f p c o cost ∧ Result xs a t.reg c m

theorem chooseColor {i : ℕ} {P Q : Program} {k j : ℕ}
    (world : World s xs a f p c o cost) (live : Live xs a s.reg c m)
    (pt : s.reg 1 = ptr xs i) (near : Near xs.length m i)
    (r : s.reg 2 = bitWord (c.inspect i).1) (b : s.reg 3 = bitWord (c.inspect i).2)
    (red : Red c i → Executes s xs a f p c o cost m P k)
    (blue : Blue c i → Executes s xs a f p c o cost m Q j) :
    Executes s xs a f p c o cost m (choose P Q) (max k j+5) := by
  have z := world.tree.null
  simp only [ProtectedColoring.inspect] at r b
  by_cases hr : i ≤ c.redEnd.val <;> by_cases hb : c.beforeBlue.val < i <;>
    simp [bitWord,hr,hb] at r b
  · let t := (s.put 29 .nil).put 21 .nil
    have go : Run (micro haltStep) s t 3 s.size := runMicro (q:=haltStep) rfl rfl
    have cov (x : ℕ) (h : c.Uncolored x) : False := by unfold ProtectedColoring.Uncolored at h;omega
    refine ⟨t,(Run.no (i:=2) (j:=27) (by simp [r,z])
      (Run.no (i:=3) (j:=27) (by simp [b,z]) go)).mono (by omega) (by omega),
      world.keep rfl ?_,.inl ⟨?_,.inl ⟨?_,cov,live.same ?_⟩⟩⟩
    all_goals first
      | solve | simp +decide [t,Store.put]
      | intro x hx; simp at hx
        simp [t,Store.put,Function.update_of_ne (show x ≠ 21 by omega),
          Function.update_of_ne (show x ≠ 29 by omega)]
  · obtain ⟨t,go,res⟩ := red ⟨hr,by omega⟩
    exact ⟨t,(Run.no (i:=2) (j:=27) (by simp [r,z]) (Run.yes (b.trans z.symm) go)).mono
      (by omega) (by omega),res⟩
  · obtain ⟨t,go,res⟩ := blue ⟨by omega,hb⟩
    exact ⟨t,(Run.yes (r.trans z.symm) (Run.no (i:=3) (j:=27) (by simp [b,z]) go)).mono
      (by omega) (by omega),res⟩
  · let t := (s.put 29 .nil).put 21 (s.reg 1)
    have go : Run (micro foundStep) s t 3 s.size :=
      runMicro (q:=foundStep) (by simp +decide [foundStep,Step.exec,Store.put,t]) rfl
    refine ⟨t,(Run.yes (r.trans z.symm) (Run.yes (b.trans z.symm) go)).mono (by omega) (by omega),
      world.keep rfl ?_,.inl ⟨?_,.inr ⟨i,⟨by omega,by omega⟩,?_,near⟩⟩⟩
    · intro x hx; simp at hx
      simp [t,Store.put,Function.update_of_ne (show x ≠ 21 by omega),
        Function.update_of_ne (show x ≠ 29 by omega)]
    all_goals simp +decide [t,Store.put,pt]

theorem execute {q : Plan} (sol : Solves xs a v c m q) (world : World s xs a f p c o cost)
    (k : Same s.reg v) (live : Live xs a v c m) :
    Executes s xs a f p c o cost m (q.code o) ((1+cost)*q.fee) := by
  induction sol generalizing s with
  | jump ex ey eu ez next =>
    obtain ⟨t,go,out⟩ := jump_runs world k live ex ey eu ez next
    exact ⟨t,go.mono (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+cost)) le_rfl,out⟩
  | @ask side e i P Q at_ near valid _ _ ih jh =>
    let u := s.put 1 (ptr xs i)
    let t := marked u (c.inspect i)
    have go := runMicro (at_.exec k world.tree.heap world.tree.null) e.zero
    have query := inspect_runs (s:=u) (world.inspect valid) rfl
      (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
      (by simp [u,Store.put]) (by simp +decide [u,Store.put,world.tree.null])
    have keep (j : Fin 32) (ok : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3) : t.reg j = s.reg j := by
      simp [t,marked,u,Store.put,ok.1,ok.2.1,ok.2.2]
    have same : Same t.reg v := fun j hj =>
      (keep j (by simp at hj;omega)).trans (k j hj)
    have wt : World t xs a f p c o cost :=
      world.keep rfl (fun j hj => keep j (by simp at hj;omega))
    obtain ⟨y,br,res⟩ := chooseColor wt (live.same same)
      (by simp +decide [t,marked,u,Store.put] : t.reg 1 = ptr xs i) near
      (by simp +decide [t,marked,Store.put]) (by simp [t,marked,Store.put])
      (fun h => ih h wt same) (fun h => jh h wt same)
    refine ⟨y,(go.seq (query.seq br)).mono ?_ (by change max s.size (max s.size s.size) ≤ _;omega),res⟩
    rw [Plan.fee,Nat.mul_add,Nat.mul_add]
    have := Nat.mul_le_mul_left (1+cost) (le_max_left P.fee Q.fee)
    have := Nat.mul_le_mul_left (1+cost) (le_max_right P.fee Q.fee)
    have := Nat.le_mul_of_pos_left e.code.cost (by omega : 0 < 1+cost)
    omega

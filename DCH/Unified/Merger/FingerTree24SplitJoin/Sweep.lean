module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Across
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def sweepStep (side : Bool) : Step R 10 :=
  .seq (downStep side) (.seq (acrossStep side) (.copy reg8 reg5))

def sweep (side : Bool) : Prog24 :=
  repeatWhileNeq reg5 rNull rGuard ((sweepStep side).toRoutine rGuard)

def sweepCost (side : Bool) (n : ℕ) := ((sweepStep side).cost + 2) * n + 1

variable {H : ℕ} {t : NTree H} {side : Bool} {d : ℕ} {a b f : Rows}
  {xs ys : ℕ → List ℕ} {g : Reg}

structure Swept (t : NTree H) (xs ys : ℕ → List ℕ) (d : ℕ) (a b f : Rows) : Prop where
  disj : b.Disjoint f
  keys : b.keys = a.keys
  fields : ∀ i, AgreeStruct a b i
  other : ∀ i, (∀ k ≤ d, i ∉ t.levelAt k) → b.lookup i = a.lookup i
  cuts : ∀ i ≤ d, DLLAt b (xs i) ∧ DLLAt b (ys i)

theorem sweep_runs {d : ℕ} {a : Rows} {g : Reg} {v : NTree d} {p : ℕ}
    (df : a.Disjoint f) (ns : v.NodesStored a p) (nd : t.allAddrs.Nodup)
    (lev : ∀ i ≤ d, t.levelAt i = xs i ++ ys i)
    (dl : ∀ i ≤ d, DLLAt a (t.levelAt i))
    (pos : ∀ i ≤ d, (if side then (ys i).head? else (xs i).getLast?) = face side (v.levelAt i))
    (cur : g reg5 = .ptr v.rootAddr) (gn : g rNull = .nil) :
    ∃ b g', (sweep side).Runs ⟨g,a ∪ f⟩ ⟨g',b ∪ f⟩ (sweepCost side (d+1)) (a ∪ f).keys.card ∧
      Swept t xs ys d a b f ∧ g' reg4 = g reg4 ∧ g' rRoot = g rRoot ∧ g' rItem = g rItem := by
  have sr : saves rRoot (sweepStep side) = true := by cases side <;> decide
  have si : saves rItem (sweepStep side) = true := by cases side <;> decide
  have go : g reg5 ≠ g rNull := by rw [cur,gn]; simp
  have top := pos d le_rfl
  rw [v.levelAt_self] at top
  have ptr : (if side then (ys d).head? else (xs d).getLast?) = some v.rootAddr :=
    top.trans (by cases side <;> rfl)
  have cut (w : Word) := across_exec (side := side) (g := Function.update g reg8 w)
    cur gn df ptr (by rw [← lev d le_rfl]; exact level_nd nd _) (by rw [← lev d le_rfl]; exact dl _ le_rfl)
  have az : (sweepStep side).allocs = 0 := by cases side <;> rfl
  cases d with
  | zero =>
    obtain ⟨b,u,ex,ch,nxt,nil,keep⟩ := cut .nil
    let z := Function.update u reg5 (u reg8)
    have step : (sweepStep side).exec ⟨g,a ∪ f⟩ = some ⟨z,b ∪ f⟩ :=
      Step.exec_seq (down_nil ns cur gn) (Step.exec_seq ex (Step.exec_copy _ _ _))
    have stop : z reg5 = z rNull := nxt.trans nil.symm
    have full := whileNeq_step (g := rGuard) go ((sweepStep side).sound rGuard step).1 (whileNeq_done stop)
    refine ⟨b,z,full.mono (by simp [sweepCost]) ?_,⟨ch.disj,ch.keys,ch.fields,?_,?_⟩,keep,saves_reg sr step,
      saves_reg si step⟩
    · simp [az,Store.size,Finmap.keys_union,ch.keys]
    · intro i hi; exact ch.other i (by rw [← lev _ le_rfl]; exact hi _ le_rfl)
    · intro i hi; obtain rfl : i = 0 := (by omega); exact ⟨ch.left,ch.right⟩
  | succ d =>
    obtain ⟨c,down,child,ends⟩ := down_child (side := side) (f := f) ns cur gn
    obtain ⟨b,u,ex,ch,nxt,nil,keep⟩ := cut (.ptr c.rootAddr)
    let z := Function.update u reg5 (u reg8)
    have step : (sweepStep side).exec ⟨g,a ∪ f⟩ = some ⟨z,b ∪ f⟩ :=
      Step.exec_seq down (Step.exec_seq ex (Step.exec_copy _ _ _))
    have below (i : ℕ) (hi : i ≤ d) : DLLAt b (t.levelAt i) := by
      refine dllAt_of_lookup_eq_on (dl _ (by omega)) ?_
      intro x hx
      apply ch.other
      rw [← lev _ le_rfl]
      exact fun hm => level_ne nd (by omega : i ≠ d+1) hx hm rfl
    obtain ⟨b',z',tail,cert,save,root,item⟩ := sweep_runs (g := z)
      ch.disj (child.congr fun x _ => ch.fields x) nd (fun i hi => lev i (by omega)) below
      (fun i hi => (pos i (by omega)).trans (ends i hi)) nxt nil
    have full := whileNeq_step go ((sweepStep side).sound rGuard step).1 tail
    refine ⟨b',z',full.mono ?_ ?_,⟨cert.disj,cert.keys.trans ch.keys,
      fun i => agreeStruct_trans (ch.fields i) (cert.fields i),?_,?_⟩,save.trans keep,
      root.trans (saves_reg sr step),
      item.trans (saves_reg si step)⟩
    · unfold sweepCost; rw [Nat.mul_succ _ (d+1)]; omega
    · simp [az,Store.size,Finmap.keys_union,ch.keys]
    · intro i hi
      exact (cert.other i (fun k hk => hi k (by omega))).trans
        (ch.other i (by rw [← lev _ le_rfl]; exact hi _ le_rfl))
    · intro i hi
      by_cases eq : i = d+1
      · subst i
        have same (x) (hx : x ∈ xs (d+1) ++ ys (d+1)) : b'.lookup x = b.lookup x := by
          rw [← lev _ le_rfl] at hx
          exact cert.other _ fun k hk hm => level_ne nd (by omega : k ≠ d+1) hm hx rfl
        exact ⟨dllAt_of_lookup_eq_on ch.left fun _ h => same _ (List.mem_append_left _ h),
          dllAt_of_lookup_eq_on ch.right fun _ h => same _ (List.mem_append_right _ h)⟩
      exact cert.cuts i (by omega)
termination_by d

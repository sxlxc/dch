module

public import DCH.IntervalTree.AddressTree
public import DCH.IntervalTree.DirectoryContent
import Mathlib.Tactic

/-! Every old address remains present exactly once. The only newly
published identifiers are allocated during this insertion. The result
holds for repeated keys, internal-page overflows and root growth. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean

def labels : (h : ℕ) → Tree h → List ℕ
  | 0,t => [t.1]
  | h+1,t => t.1::t.2.entries.flatMap (fun c => labels h c.data)

def forest (h : ℕ) (v : Growth (Tree h)) := v.elems.flatMap (labels h)

def Valid (g n h : ℕ) (t : Tree h) := Cached.Valid g n h (forget h t)

theorem child_valid {g n h : ℕ} (t : Tree (h+1)) (v : Valid g n (h+1) t)
    (c : Child (Tree h)) (hc : c ∈ t.2.entries) : Valid g g h c.data :=
  (v.2 (c.map (forget h)) (by change _ ∈ (t.2.map (forget h)).entries; rw [Store.map_entries]; exact List.mem_map_of_mem hc)).2

theorem focused (h : ℕ) (t : Tree (h+1)) (x : ℝ) : (Directory.seek x t.2.dir []).ret.entry ∈ t.2.entries := by
  rw [(Directory.seek_spec x t.2.dir []).1,←t.2.dir.page.position_lookup]
  change _ ∈ t.2.dir.page.entries
  rw [←t.2.dir.page.position_eq x]; exact List.mem_append_right _ List.mem_cons_self

theorem count_fields {g n h} (t : Tree (h+1)) (v : Valid g n (h+1) t) : t.2.entries.length = t.2.arity := by
  have count := v.1.count
  change (t.2.map _).entries.length = t.2.arity at count
  simpa only [Store.map_entries,List.length_map] using count

private theorem replace_count (x : ℝ) (h : ℕ) (t : Tree (h+1)) (v : Growth (Tree h)) (i : ℕ) :
    ((t.2.replacement x (v.map (entry h))).flatMap (fun c => labels h c.data)).count i+
        (labels h (Directory.seek x t.2.dir []).ret.entry.data).count i =
      (t.2.entries.flatMap (fun c => labels h c.data)).count i+(forest h v).count i := by
  let pos := t.2.dir.page.position x
  have exactPos : (Directory.seek x t.2.dir []).ret.entry = pos.val :=
    (Directory.seek_spec x t.2.dir []).1.trans (t.2.dir.page.position_lookup x).symm
  have ext := t.2.dir.page.position_eq x
  change pos.left++pos.val::pos.right = t.2.entries at ext
  have re (s : Tree h) : (entry h s).data = s := by cases h <;> rfl
  rw [exactPos,←ext]
  simp [Store.replacement,pos,forest,List.flatMap_map,re,Nat.add_comm,Nat.add_left_comm]

theorem identity {g n h : ℕ} (hg : 2≤g) (t : Tree h) (v : Valid g n h t) (parent fresh : ℕ) (x : ℝ) :
    let out := (grow g x parent fresh h t).ret
    fresh ≤ out.fresh ∧ ∀ i, (forest h out.result).count i =
      (labels h t).count i + if fresh ≤ i ∧ i < out.fresh then 1 else 0 := by
  induction h generalizing n parent fresh with
  | zero =>
    by_cases eq : x=t.2
    · simp [grow,eq,forest,Growth.elems]
    · by_cases lt : x<t.2 <;>
        simp only [grow,eq,lt,ite_false,ite_true,forest,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          labels,List.cons_append,List.nil_append,List.count_cons,List.count_nil,Nat.zero_add]
      all_goals
        refine ⟨Nat.le_succ _,fun i => ?_⟩
        by_cases same : fresh=i
        · subst i; simp [Nat.add_comm]
        · have no : ¬(fresh ≤ i ∧ i < fresh+1) := by omega
          simp only [beq_iff_eq,same,ite_false,no,Nat.add_zero,Nat.zero_add]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret
    let z := (grow g x t.1 fresh h c.entry.data).ret
    let up := (t.2.repair g c (z.result.map (entry h))).ret
    have ⟨inc,child⟩ := ih c.entry.data (child_valid t v _ (focused h t x)) t.1 fresh
    change fresh ≤ z.fresh at inc
    have seq := Store.repair_entries hg t.2 (count_fields t v) x (z.result.map (entry h))
    change up.elems.flatMap Store.entries = _ at seq
    have all (i : ℕ) : ((up.elems.flatMap Store.entries).flatMap (fun c => labels h c.data)).count i =
        (t.2.entries.flatMap (fun c => labels h c.data)).count i+(if fresh ≤ i ∧ i < z.fresh then 1 else 0) := by
      rw [seq]; have replaced := replace_count x h t z.result i
      have earlier := child i; change (forest h z.result).count i = (labels h c.entry.data).count i+(if fresh ≤ i ∧ i < z.fresh then 1 else 0) at earlier
      change _ + (labels h c.entry.data).count i = _ at replaced; omega
    change fresh ≤ (attach t.1 parent z up).fresh ∧ ∀ i, (forest (h+1) (attach t.1 parent z up).result).count i = (labels (h+1) t).count i+(if fresh ≤ i ∧ i < (attach t.1 parent z up).fresh then 1 else 0)
    cases eq : up with
    | one r =>
      refine ⟨inc,fun i => ?_⟩
      have sum := all i; rw [eq] at sum
      simp only [attach,forest,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil,labels,List.count_cons] at sum ⊢
      by_cases born : fresh ≤ i ∧ i < z.fresh <;> simp [born] at sum ⊢ <;> omega
    | two a b =>
      refine ⟨inc.trans (Nat.le_succ _),fun i => ?_⟩
      have sum := all i; rw [eq] at sum
      simp only [Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append,List.count_append] at sum
      change (forest (h+1) (.two (t.1,a) (z.fresh,b))).count i = (labels (h+1) t).count i+if fresh ≤ i ∧ i<z.fresh+1 then 1 else 0
      simp only [forest,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil,labels,List.count_append,List.count_cons]
      by_cases s : z.fresh=i
      · subst i; simp [inc] at *; omega
      · have same : (fresh ≤ i ∧ i<z.fresh+1) ↔ fresh ≤ i ∧ i<z.fresh := by omega
        simp only [beq_iff_eq,s,ite_false,same]; omega

def Root.labels : Root → List ℕ | .empty => [] | .live h t => Addressed.labels h t

def State.Valid (g : ℕ) (s : State) := s.root.forget.Valid g ∧ s.root.labels.Nodup ∧ ∀ i ∈ s.root.labels, i<s.fresh

theorem empty_valid (g : ℕ) : empty.Valid g := ⟨trivial,List.nodup_nil,by simp [empty,Root.labels]⟩

theorem add_valid {g : ℕ} (hg : 2≤g) (x : ℝ) (s : State) (wf : s.Valid g) :
    let out := (add g x s).ret.1
    out.Valid g ∧ ∀ i ∈ s.root.labels, i ∈ out.root.labels := by
  have treeok := (add_sim g x s).1 ▸ (Cached.Root.step hg x s.root.forget wf.1).1
  cases s with | mk root n =>
    cases root with
    | empty => exact ⟨⟨treeok,List.nodup_singleton _,fun i hi => (List.mem_singleton.mp hi) ▸ Nat.lt_succ_self _⟩,fun _ hi => (List.not_mem_nil hi).elim⟩
    | live h t =>
      have ⟨inc,pop⟩ := identity hg t wf.1 n (n+1) x
      let step := (grow g x n (n+1) h t).ret
      have oldSmall (i) : (labels h t).count i ≤ 1 := List.nodup_iff_count_le_one.mp wf.2.1 i
      have absent (i) (hi : n ≤ i) : (labels h t).count i = 0 := List.count_eq_zero.mpr (fun m => (Nat.not_lt_of_le hi) (wf.2.2 i m))
      have result (i : ℕ) : (add g x ⟨.live h t,n⟩).ret.1.root.labels.count i =
          (forest h step.result).count i + if step.result.extra=1 ∧ n=i then 1 else 0 := by
        change (match step.result with | .one b => Root.live h b | .two a b => .live (h+1) (pair n a b)).labels.count i = _
        have get (k : Tree h) : (entry h k).data = k := by cases h <;> rfl
        cases step.result <;> simp [Root.labels,labels,pair,Store.entries,Directory.link,Directory.page,Page.entries,get,List.count_cons,
          forest,Growth.elems,Growth.extra,beq_iff_eq,Nat.add_comm]
      change n+1 ≤ step.fresh at inc
      refine ⟨⟨treeok,?_,?_⟩,?_⟩
      · apply List.nodup_iff_count_le_one.mpr
        intro i; rw [result,show (forest h step.result).count _ = _ from pop _]
        by_cases lt : i<n
        · have ne : n≠i := by omega
          simp [ne,show ¬ n+1 ≤ i by omega,oldSmall]
        · rw [absent i (by omega)]
          split_ifs <;> omega
      · intro i m
        have pos := List.count_pos_iff.mpr m
        rw [result,show (forest h step.result).count _ = _ from pop _] at pos
        change i < step.fresh
        by_contra! large
        rw [absent i (by omega)] at pos
        change _ + (if n+1 ≤ i ∧ i < step.fresh then _ else _) + _ > 0 at pos
        split_ifs at pos <;> omega
      · intro i mem; apply List.count_pos_iff.mp
        rw [result,show (forest h step.result).count _ = _ from pop _]
        have positive := List.count_pos_iff.mpr mem; change 0 < (labels h t).count i at positive
        omega

end DCH.IntervalTree.BTree.Addressed

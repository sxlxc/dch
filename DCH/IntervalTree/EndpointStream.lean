module

public import DCH.IntervalTree.ReportWrite
import Mathlib.Tactic

/-! Publish the complete endpoint prefix of a carry or deletion report
before changing its chunk owners. All old active lines remain covered
during the entire prefix, including when it contains repeated keys. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Set Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem start_sound (hp : VerticalHeap H D) (point : ℕ → Point) (g : ℕ) (pool : Finset ℕ) :
    Sound hp point g (fun _ => ∅) (start hp) ∧ (start hp).Within pool := by
  have absent (i : ℕ) : (start hp).db.links.actual.owner i=none := rfl
  exact ⟨⟨Addressed.empty_valid _,fun _ h => by contradiction,fun i _ h => by rw [absent] at h; contradiction,
    BucketMemory.empty_valid hp point,fun i _ ne => (ne (absent i)).elim,
    fun _ _ h => by contradiction,fun _ => Nat.lt_irrefl 0,fun _ h => h.elim (by simp)⟩,
    fun i _ h => by rw [absent] at h; contradiction⟩

theorem insertKey_sound {g activity} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (v : Sound hp point g activity s) (pool : Finset ℕ) (inside : s.Within pool) (x : ℝ) :
    let z := (insertKey hp g point s x).ret
    Sound hp point g activity z ∧ z.Within pool ∧
      (∀ k, k ∈ z.endpoints.root.forget.keys ↔ k=x ∨ k ∈ s.endpoints.root.forget.keys) ∧
      (∀ i, z.db.links.canonical.owner i=none ↔ s.db.links.canonical.owner i=none) ∧ z.bounds=s.bounds := by
  let z := (insertKey hp g point s x).ret
  let inserted := (Addressed.add g x s.endpoints).ret
  have fieldsSpec := Addressed.putExtent_ok hg x s.endpoints v.tree s.extents v.fields
  have result : z.toState=(extend g hp point s.toState x).ret := by simp [z,insertKey,extend,fieldsSpec.1]
  have ⟨tree,store,home,covers⟩ := extend_ok hg hp point activity s.toState x v.tree v.store v.homes v.cover
  rw [←result] at tree store home covers
  have ⟨_,canon,actual⟩ := BucketMemory.splits_ok hp point s.bounds s.db v.store inserted.2
  have dbEq : z.db=(BucketMemory.splits hp point s.bounds s.db inserted.2).ret := by simp [z,insertKey,fieldsSpec.1,inserted]
  rw [←dbEq] at canon actual
  have rt : z.endpoints=inserted.1 := by simp [z,insertKey,inserted,fieldsSpec.1]
  have old (i) (live : z.db.links.actual.owner i≠none) : s.db.links.actual.owner i≠none := by
    intro no; apply live; rw [actual]; simp [no,BucketMemory.touched]
  have pointers : z.Pointers := by
    intro i u current
    by_cases hit : BucketMemory.touched inserted.2 (s.db.links.actual.owner i)
    · rw [actual,ite_eq_left hit,←canon] at current
      have located := home i u current
      obtain ⟨site,seen,addr,_⟩ := owner_site tree.1 located.1 located.2
      exact ⟨site,seen,addr⟩
    · rw [actual,ite_eq_right hit] at current
      obtain ⟨site,was,addr⟩ := v.pointers i u current
      have off : site.addr ∉ inserted.2.map Addressed.Event.old := fun m => hit ⟨_,m,addr ▸ current⟩
      obtain ⟨after,found,atU,_,_⟩ := Addressed.update_span hg s.endpoints v.tree x site was off
      rw [rt]; exact ⟨after,found,atU.trans addr⟩
  refine ⟨⟨tree,fieldsSpec.2.1,pointers,store,fun a b aa ab eq => v.distinct a b (old _ aa) (old _ ab) eq,home,?_,covers⟩,?_,?_,?_,rfl⟩
  · intro u; rw [show z.db=_ from dbEq]; exact BucketMemory.splits_density hp point s.bounds s.db v.store inserted.2 u (v.dense u)
  · intro i u mem; obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (old i (mem ▸ by simp)); exact inside i k hk
  · intro k; rw [show z.endpoints=_ from rt,show inserted.1.root.forget=_ from (Addressed.add_sim ..).1]
    exact (Cached.Root.step hg x s.endpoints.root.forget v.tree.1).2.1 k
  · intro i; rw [show z.db.links.canonical.owner=_ from canon]; simp [BucketMemory.finalHome]

def keys (hp : VerticalHeap H D) (g : ℕ) (point : ℕ → Point) (s : Mutable H) : List ℝ → TimeM ℕ (Mutable H)
  | [] => ⟨s,1⟩
  | x::xs => let z := insertKey hp g point s x; let n := keys hp g point z.ret xs; ⟨n.ret,z.time+n.time+1⟩

theorem keys_sound {g activity} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (v : Sound hp point g activity s) (pool : Finset ℕ) (inside : s.Within pool) (xs : List ℝ) :
    let z := (keys hp g point s xs).ret
    Sound hp point g activity z ∧ z.Within pool ∧
      (∀ k, k ∈ z.endpoints.root.forget.keys ↔ k ∈ xs ∨ k ∈ s.endpoints.root.forget.keys) ∧
      (∀ i, z.db.links.canonical.owner i=none ↔ s.db.links.canonical.owner i=none) ∧ z.bounds=s.bounds := by
  induction xs generalizing s with
  | nil => exact ⟨v,inside,by simp [keys],by simp [keys],rfl⟩
  | cons x xs ih =>
    have ⟨one,allowed,kept,home,fields⟩ := insertKey_sound hg hp point s v pool inside x
    have ⟨rest,allowed',allKeys,allHome,allFields⟩ := ih _ one allowed
    refine ⟨rest,allowed',?_,fun i => (allHome i).trans (home i),allFields.trans fields⟩
    intro a
    rw [show a ∈ (keys hp g point s (x::xs)).ret.endpoints.root.forget.keys ↔ _ from allKeys a,kept,List.mem_cons]; tauto

end DCH.IntervalTree.Maintenance

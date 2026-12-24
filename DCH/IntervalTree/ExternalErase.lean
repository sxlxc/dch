module

public import DCH.IntervalTree.ReportWrite
import Mathlib.Tactic

/-! External deletion detaches an input ticket from both the canonical
catalog and its actual heap, including a retained superfluous line. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean BucketMemory Set
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def discard (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (i : ℕ) : TimeM ℕ (Mutable H) :=
  let z := BucketMemory.erase hp point s.db i
  ⟨{s with db := z.ret},z.time+1⟩

theorem discard_sound {g active} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (v : Sound hp point g active s)
    (i : ℕ) (hidden : s.db.links.canonical.owner i=none) :
    let out := (discard hp point s i).ret
    Sound hp point g active out ∧ out.db.links.canonical=s.db.links.canonical ∧
      out.db.links.actual.owner=Function.update s.db.links.actual.owner i none := by
  have ⟨valid,distinct,home,actual,_⟩ := BucketMemory.erase_ok hp point s.db v.store v.distinct i
  let out := (discard hp point s i).ret
  have previous (j u) (member : out.db.links.actual.owner j=some u) : j≠i ∧ s.db.links.actual.owner j=some u := by
    rw [show out.db.links.actual.owner=_ from actual] at member
    by_cases eq : j=i
    · subst j; simp at member
    · exact ⟨eq,(Function.update_of_ne eq ..).symm.trans member⟩
  refine ⟨⟨v.tree,v.fields,fun j u m => v.pointers j u (previous j u m).2,valid,distinct,?_,?_,?_⟩,home,actual⟩
  · intro j u seen; exact v.homes j u (by rwa [show out.db.links.canonical=_ from home] at seen)
  · intro k
    have old := Registry.populations v.store.1 k
    have now := Registry.populations valid.1 k
    have fixed : Registry.fixed s.db.links k ⊆ Registry.fixed out.db.links k := by
      intro j hj; obtain ⟨a,canon⟩ := (old.2.2.2.1 j).mp hj
      have ne : j≠i := by intro eq; subst j; rw [hidden] at canon; contradiction
      apply (now.2.2.2.1 j).mpr; rw [home,actual,Function.update_of_ne ne]; exact ⟨a,canon⟩
    have exc : Registry.extra out.db.links k ⊆ Registry.extra s.db.links k := by
      intro j hj; obtain ⟨a,unsettled⟩ := (now.2.2.1 j).mp hj
      rw [home] at unsettled; exact (old.2.2.1 j).mpr ⟨(previous j k a).2,unsettled⟩
    exact (Registry.dense_iff valid.1 k).mpr ((Finset.card_le_card exc).trans (((Registry.dense_iff v.store.1 k).mp (v.dense k)).trans (Finset.card_le_card fixed)))
  · intro j act; obtain ⟨⟨u,assigned⟩,bounds,z,geo,held,fit⟩ := v.cover j act
    have ne : j≠i := by intro eq; subst j; rw [hidden] at assigned; contradiction
    exact ⟨⟨u,by rwa [show out.db.links.canonical=_ from home]⟩,bounds,z,geo,by rw [show out.db.links.actual.owner=_ from actual,Function.update_of_ne ne]; exact held,fit⟩

def eraseLine (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (i : ℕ) : TimeM ℕ (Mutable H) :=
  let old := write hp point s i none
  let drop := discard hp point old.ret i
  ⟨drop.ret,old.time+drop.time+1⟩

theorem eraseLine_ok {g active} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (v : Sound hp point g active s)
    (pool : Finset ℕ) (inside : s.Within pool) (i : ℕ) (inPool : i ∈ pool) (unique : Set.InjOn point pool) :
    let out := (eraseLine hp point s i).ret
    Sound hp point g (Function.update active i ∅) out ∧ out.Within (pool.erase i) ∧ out.db.links.canonical.owner i=none ∧
      out.db.links.actual.owner i=none ∧ ∀ j, j≠i → out.db.links.canonical.owner j=s.db.links.canonical.owner j := by
  let mid := (write hp point s i none).ret
  have fresh (j) (kept : s.db.links.actual.owner j≠none) (eq : point j=point i) : j=i := by
    obtain ⟨u,atU⟩ := Option.ne_none_iff_exists'.mp kept; exact unique (inside j u atU) inPool eq
  have valid : Sound hp point g (Function.update active i ∅) mid := write_sound hp point s v i fresh none (by simp)
  have scope := write_within hp point s v pool inside i inPool unique none
  have home : mid.db.links.canonical.owner=Function.update s.db.links.canonical.owner i none :=
    (BucketMemory.changeLine_ok hp point s.extents s.db v.store v.distinct i fresh none v.dense).2.2.1
  have cleared : mid.db.links.canonical.owner i=none := by rw [home,Function.update_self]
  have ⟨ok,canonical,actual⟩ := discard_sound hp point mid valid i cleared
  have new_ := (congrArg Incidence.Fields.owner canonical).trans home
  refine ⟨ok,?_,(congrFun new_ i).trans (Function.update_self ..),(congrFun actual i).trans (Function.update_self ..),
    fun j ne => (congrFun new_ j).trans (Function.update_of_ne ne ..)⟩
  intro j u kept; rw [show (eraseLine hp point s i).ret.db.links.actual.owner=_ from actual] at kept
  by_cases eq : j=i
  · subst j; simp at kept
  · rw [Function.update_of_ne eq] at kept
    exact Finset.mem_erase.mpr ⟨eq,scope j u kept⟩

end DCH.IntervalTree.Maintenance
